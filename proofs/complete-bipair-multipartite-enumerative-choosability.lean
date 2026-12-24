import OMAStatements.S_complete_bipair_multipartite_enumerative_choosability

-- Problem: complete-bipair-multipartite-enumerative-choosability
-- Upstream: https://arxiv.org/abs/2611.28340, Section 1.2
-- Credit: @EugeneDraitsev

/-
We compare a common palette with arbitrary lists pair by pair. A part can use a
colour twice only from its intersection. Give the common palette a nested initial
segment of that size for each part. Split the two counts by the parts repeating a
colour from these segments, respectively from the actual intersections.

The remaining comparison is between a uniform palette with nested restrictions
on repetitions and systems of distinct representatives of the remaining lists.
A large allowed set for repetitions on one side corresponds to a large union of
the two lists on the other. We count the uniform assignments by first placing
the repeated colours injectively. A double count with one placement marked gives
upper bounds for this sum. On the list side we use greedy choices, followed by
a quantitative version of Hall's theorem which retains the gains from large unions.

The main comparisons are sdr_domination for the residual lists and count_bound
for the original pairs. The last equivalences identify the counts with the two
graph colouring functions in the statement.
-/

namespace PairLists
open Finset
open OMA.S_complete_bipair_multipartite_enumerative_choosability

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Partial choices are extended by zero off their specified domain. -/
def choices (A : Finset α) (L : α → Finset ℕ) : Finset (α → ℕ) :=
  Fintype.piFinset fun v => if v ∈ A then L v else {0}

noncomputable def reps (A : Finset α) (L : α → Finset ℕ) : Finset (α → ℕ) := by
  classical
  exact (choices A L).filter fun f => Set.InjOn f (↑A : Set α)

variable {A : Finset α} {L : α → Finset ℕ} {f : α → ℕ}

lemma mem_choices : f ∈ choices A L ↔ (∀ x ∈ A, f x ∈ L x) ∧ (∀ x, x ∉ A → f x = 0) := by
  rw [choices, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun x hx => by simpa [hx] using h x, fun x hx => by simpa [hx] using h x⟩
  · rintro ⟨h,g⟩ x
    by_cases hx : x ∈ A
    · simpa [hx] using h x hx
    · simp [hx,g x hx]

lemma mem_reps : f ∈ reps A L ↔
    (∀ x ∈ A, f x ∈ L x) ∧ (∀ x, x ∉ A → f x = 0) ∧ Set.InjOn f (↑A : Set α) := by
  classical
  simp only [reps, mem_filter, mem_choices, and_assoc]

lemma reps_empty (L : α → Finset ℕ) : (reps ∅ L).card = 1 := by
  have he : reps ∅ L = {fun _ => 0} := by
    ext f
    simp [mem_reps, funext_iff]
  rw [he, card_singleton]

lemma reps_image (hf : f ∈ reps A L) : (A.image f).card = A.card :=
  card_image_of_injOn (mem_reps.mp hf).2.2

lemma extend_rep {v : α} (hv : v ∉ A) (hf : f ∈ reps A L) {c : ℕ}
    (hc : c ∈ L v \ A.image f) : Function.update f v c ∈ reps (insert v A) L := by
  obtain ⟨hl,hz,hinj⟩ := mem_reps.mp hf
  obtain ⟨hcv,hn⟩ := mem_sdiff.mp hc
  refine mem_reps.mpr ⟨?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · simpa
    · rw [Function.update_of_ne (show x ≠ v by rintro rfl; contradiction)]
      exact hl x hx
  · intro x hx
    simp only [mem_insert, not_or] at hx
    rw [Function.update_of_ne hx.1, hz x hx.2]
  · intro x hx y hy he
    rcases mem_insert.mp hx with hx|hx <;> rcases mem_insert.mp hy with hy|hy
    · exact hx.trans hy.symm
    · subst x
      rw [Function.update_self, Function.update_of_ne (show y ≠ v by rintro rfl; contradiction)] at he
      exact False.elim (hn (mem_image.mpr ⟨y,hy,he.symm⟩))
    · subst y
      rw [Function.update_self, Function.update_of_ne (show x ≠ v by rintro rfl; contradiction)] at he
      exact False.elim (hn (mem_image.mpr ⟨x,hx,he⟩))
    · rw [Function.update_of_ne (show x ≠ v by rintro rfl; contradiction),
        Function.update_of_ne (show y ≠ v by rintro rfl; contradiction)] at he
      exact hinj hx hy he

lemma restrict_rep {v : α} (hv : v ∉ A) (hf : f ∈ reps (insert v A) L) :
    Function.update f v 0 ∈ reps A L ∧ f v ∈ L v \ A.image (Function.update f v 0) := by
  obtain ⟨hl,hz,hinj⟩ := mem_reps.mp hf
  have eq (x) (hx : x ∈ A) : Function.update f v 0 x = f x :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨mem_reps.mpr ⟨?_,?_,?_⟩, mem_sdiff.mpr ⟨hl v (mem_insert_self _ _),?_⟩⟩
  · intro x hx
    rw [eq x hx]
    exact hl x (mem_insert_of_mem hx)
  · intro x hx
    by_cases h : x = v
    · simp [h]
    · rw [Function.update_of_ne h, hz x (by simp [h,hx])]
  · intro x hx y hy he
    rw [eq x hx, eq y hy] at he
    exact hinj (mem_insert_of_mem hx) (mem_insert_of_mem hy) he
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rw [eq x hx] at he
    have := hinj (mem_insert_of_mem hx) (mem_insert_self _ _) he
    exact hv (this ▸ hx)

lemma reps_last (A : Finset α) (L : α → Finset ℕ) {v : α} (hv : v ∉ A) :
    (reps (insert v A) L).card = ∑ f ∈ reps A L, (L v \ A.image f).card := by
  rw [← card_sigma]
  refine card_bij' (fun f _ => ⟨Function.update f v 0, f v⟩)
    (fun p _ => Function.update p.1 v p.2)
    (fun f hf => mem_sigma.mpr (restrict_rep hv hf))
    (fun p hp => extend_rep hv (mem_sigma.mp hp).1 (mem_sigma.mp hp).2) ?_ ?_
  · intro f _
    simp [Function.update_idem]
  · rintro ⟨f,c⟩ hp
    have h : f v = 0 := (mem_reps.mp (mem_sigma.mp hp).1).2.1 v hv
    simp only [Function.update_idem, Function.update_self]
    rw [← h, Function.update_eq_self]

def dropColor (L : α → Finset ℕ) (c : ℕ) := fun x => (L x).erase c

lemma drop_rep {c : ℕ} :
    f ∈ reps A (dropColor L c) ↔ f ∈ reps A L ∧ c ∉ A.image f := by
  simp only [mem_reps, dropColor, mem_erase, mem_image]
  constructor
  · rintro ⟨h,hz,hi⟩
    exact ⟨⟨fun x hx => (h x hx).2,hz,hi⟩,fun ⟨x,hx,he⟩ => (h x hx).1 he⟩
  · rintro ⟨⟨h,hz,hi⟩,hn⟩
    exact ⟨fun x hx => ⟨fun he => hn ⟨x,hx,he⟩,h x hx⟩,hz,hi⟩

lemma reps_first (A : Finset α) (L : α → Finset ℕ) {v : α} (hv : v ∉ A) :
    (reps (insert v A) L).card = ∑ c ∈ L v, (reps A (dropColor L c)).card := by
  classical
  rw [reps_last A L hv]
  have h (f : α → ℕ) : (L v \ A.image f) = (L v).filter (fun c => c ∉ A.image f) := by
    ext; simp
  have g (c : ℕ) : reps A (dropColor L c) = (reps A L).filter (fun f => c ∉ A.image f) := by
    ext; rw [drop_rep, mem_filter]
  simp only [h, g, card_filter]
  rw [sum_comm]

end PairLists

namespace PairLists
open Finset

variable {α : Type} [DecidableEq α]

def Hall (A : Finset α) (L : α → Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card ≤ (S.biUnion L).card

def free (A : Finset α) (L : α → Finset ℕ) (v : α) : Prop :=
  ∀ c ∈ L v, Hall (A.erase v) (dropColor L c)

variable {A : Finset α} {L : α → Finset ℕ}

lemma drop_one (S : Finset ℕ) (c : ℕ) : S.card ≤ (S.erase c).card + 1 := by
  by_cases h : c ∈ S
  · rw [card_erase_of_mem h]; omega
  · rw [erase_eq_of_notMem h]; omega

lemma free_of_tight (h : Hall A L) {v : α}
    (ht : ∀ S ⊆ A.erase v, S.card = (S.biUnion L).card → ∀ c ∈ L v, c ∉ S.biUnion L) :
    free A L v := by
  intro c hc S hs
  have he : S.biUnion (dropColor L c) = (S.biUnion L).erase c := by
    ext x
    simp only [mem_biUnion, dropColor, mem_erase]
    constructor
    · rintro ⟨i,hi,hx,hxi⟩
      exact ⟨hx,i,hi,hxi⟩
    · rintro ⟨hx,i,hi,hxi⟩
      exact ⟨i,hi,hx,hxi⟩
  rw [he]
  have hl := h S (hs.trans (erase_subset _ _))
  rcases hl.eq_or_lt with hh|hh
  · rw [erase_eq_of_notMem (ht S hs hh c hc)]
    exact hl
  · have := drop_one (S.biUnion L) c
    omega

lemma hall_dichotomy (h : Hall A L) :
    (∀ v ∈ A, free A L v) ∨ ∃ v ∈ A, free A L v ∧
      ∃ U ⊆ A, v ∈ U ∧ U.card = (U.biUnion L).card := by
  classical
  let tight := A.powerset.filter fun S => S.Nonempty ∧ S.card = (S.biUnion L).card
  by_cases he : tight.Nonempty
  · obtain ⟨U,hu,hmin⟩ := exists_min_image tight card he
    obtain ⟨hsub,⟨v,hv⟩,htu⟩ := mem_filter.mp hu
    have huA := mem_powerset.mp hsub
    refine Or.inr ⟨v,huA hv,free_of_tight h ?_,U,huA,hv,htu⟩
    intro S hs ht c hc hcs
    have hsA := hs.trans (erase_subset _ _)
    have hnv : v ∉ S := fun h' => notMem_erase _ _ (hs h')
    have hcap : (U ∩ S).biUnion L ⊆ U.biUnion L ∩ S.biUnion L := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,hx⟩,
        mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,hx⟩⟩
    have huS := h (U ∪ S) (union_subset huA hsA)
    rw [union_biUnion] at huS
    have huI := h (U ∩ S) (inter_subset_left.trans huA)
    have hleft := card_union_add_card_inter U S
    have hright := card_union_add_card_inter (U.biUnion L) (S.biUnion L)
    have hc' := card_le_card hcap
    have hpos : 0 < (U.biUnion L ∩ S.biUnion L).card :=
      card_pos.mpr ⟨c,mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,hv,hc⟩,hcs⟩⟩
    have hsm := hmin (U ∩ S) (mem_filter.mpr
      ⟨mem_powerset.mpr (inter_subset_left.trans huA),card_pos.mp (by omega),by omega⟩)
    have eq := eq_of_subset_of_card_le inter_subset_left hsm
    have hi : v ∈ U ∩ S := by rw [eq]; exact hv
    exact hnv (mem_inter.mp hi).2
  · refine Or.inl fun v _ => free_of_tight h ?_
    intro S hs ht c _ hc
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp hc
    exact he ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (erase_subset _ _)),⟨i,hi⟩,ht⟩⟩

/-- If v lies in a tight set, all its colours must be used after omitting
its partner w. Thus a large union of the two lists pays for a final choice. -/
lemma reserve_partner [Fintype α] {U : Finset α} (hu : U ⊆ A) {v w : α} (hv : v ∈ U)
    (ht : U.card = (U.biUnion L).card) (hw : w ∈ A) {b : ℕ} (hb : 0 < b)
    (hs : A.card + b ≤ (L v ∪ L w).card) :
    (b+1) * (reps (A.erase w) L).card ≤ (reps A L).card := by
  have hv' : L v ⊆ U.biUnion L := fun _ h => mem_biUnion.mpr ⟨v,hv,h⟩
  have hn : w ∉ U := by
    intro h
    have h' := card_le_card (union_subset hv' (show L w ⊆ U.biUnion L from
      fun _ hh => mem_biUnion.mpr ⟨w,h,hh⟩))
    have := card_le_card hu
    omega
  have hu' : U ⊆ A.erase w := fun i hi => mem_erase.mpr
    ⟨by rintro rfl; contradiction,hu hi⟩
  have he := reps_last (A.erase w) L (notMem_erase w A)
  rw [insert_erase hw] at he
  rw [he, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro f hf
  obtain ⟨hl,_,hfi⟩ := mem_reps.mp hf
  have him : U.image f = U.biUnion L := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact mem_biUnion.mpr ⟨i,hi,hl i (hu' hi)⟩
    · rw [card_image_of_injOn (hfi.mono (show (↑U : Set α) ⊆ ↑(A.erase w) from hu')),ht]
  have hvf : L v ⊆ (A.erase w).image f := hv'.trans (him ▸ image_subset_image hu')
  have hsub : L v ∪ L w ⊆ (A.erase w).image f ∪ (L w \ (A.erase w).image f) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (hvf hx)
    · by_cases hi : x ∈ (A.erase w).image f
      · exact mem_union_left _ hi
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hi⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [reps_image hf,card_erase_of_mem hw] at hc
  have := card_pos.mpr (show A.Nonempty from ⟨w,hw⟩)
  omega

end PairLists

namespace PairLists
open Finset

abbrev Vert (r : ℕ) := Fin r × Fin 2

variable {r k : ℕ} {S T : Finset (Fin r)} {A : Finset (Vert r)}
  {L : Vert r → Finset ℕ} {b R : Fin r → ℕ}

def both (S : Finset (Fin r)) : Finset (Vert r) := S ×ˢ univ

lemma mem_both {v : Vert r} : v ∈ both S ↔ v.1 ∈ S := by simp [both]

lemma card_both (S : Finset (Fin r)) : (both S).card = 2 * S.card := by
  simp [both, mul_comm]

def mate (v : Vert r) : Vert r := (v.1, 1-v.2)

lemma mate_ne (v : Vert r) : mate v ≠ v := by
  rcases v with ⟨i,u⟩
  fin_cases u <;> simp [mate]

def cover (L : Vert r → Finset ℕ) (i : Fin r) : Finset ℕ :=
  L (i,0) ∪ L (i,1)

lemma cover_mate (L : Vert r → Finset ℕ) (v : Vert r) :
    L v ∪ L (mate v) = cover L v.1 := by
  rcases v with ⟨i,u⟩
  fin_cases u <;> simp [mate,cover,union_comm]

def bonus (b R : Fin r → ℕ) (i : Fin r) : ℚ := 1 + (b i : ℚ) / (2 * R i)

def weight (b R : Fin r → ℕ) (T : Finset (Fin r)) : ℚ := ∏ i ∈ T, bonus b R i

lemma bonus_pos (b R : Fin r → ℕ) (i : Fin r) : 0 < bonus b R i := by
  unfold bonus
  positivity

lemma weight_pos (b R : Fin r → ℕ) (T : Finset (Fin r)) : 0 < weight b R T :=
  prod_pos fun i _ => bonus_pos b R i

lemma weight_eq {i : Fin r} (hi : i ∈ T) :
    weight b R T = bonus b R i * weight b R (T.erase i) :=
  (mul_prod_erase T (bonus b R) hi).symm

/-- b records a lower bound for the excess in a marked union. The ranks R
are any distinct positive integers. A mark of rank j earns a factor 1+b/(2j). -/
structure Ready (A : Finset (Vert r)) (L : Vert r → Finset ℕ)
    (k : ℕ) (T : Finset (Fin r)) (b R : Fin r → ℕ) : Prop where
  hall : Hall A L
  size : k + T.card ≤ A.card
  many : ∀ v ∈ A, k ≤ (L v).card
  intact : both T ⊆ A
  big : ∀ i ∈ T, max A.card (2*k) + b i ≤ (cover L i).card
  pos : ∀ i ∈ T, 0 < b i
  rank : ∀ i ∈ T, 0 < R i
  inj : Set.InjOn R (↑T : Set (Fin r))

lemma Ready.next (h : Ready A L k T b R) {v : Vert r} (hv : v ∈ A) (hf : free A L v)
    {A' : Finset (Vert r)} (ha : A' ⊆ A.erase v) (hst : S ⊆ T)
    (hsize : k-1 + S.card ≤ A'.card) (hwhole : both S ⊆ A')
    {c : ℕ} (hc : c ∈ L v) : Ready A' (dropColor L c) (k-1) S b R := by
  refine ⟨fun U hu => hf c hc U (hu.trans ha),hsize,?_,hwhole,?_,
    fun i hi => h.pos i (hst hi),fun i hi => h.rank i (hst hi),h.inj.mono hst⟩
  · intro w hw
    have := h.many w (mem_erase.mp (ha hw)).2
    unfold dropColor
    have := drop_one (L w) c
    omega
  · intro i hi
    have he : cover (dropColor L c) i = (cover L i).erase c := by
      ext x
      simp only [cover, dropColor, mem_union, mem_erase]
      tauto
    rw [he]
    have := drop_one (cover L i) c
    have ht := h.big i (hst hi)
    have hs := card_le_card ha
    rw [card_erase_of_mem hv] at hs
    have := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
    omega

lemma Ready.pick (h : Ready A L k T b R) (hne : A.Nonempty) (hf : ∀ v ∈ A, free A L v)
    (hu : ∀ v ∈ A, v.1 ∈ T) :
    ∃ v ∈ A, v.1 ∈ T ∧ free A L v ∧
      (max k 1 : ℕ) * bonus b R v.1 ≤ ((L v).card : ℚ) := by
  have he : A = both T := Subset.antisymm (fun v hv => mem_both.mpr (hu v hv)) h.intact
  have hs := h.size
  rw [he,card_both] at hs
  have hn := card_pos.mpr hne
  rw [he,card_both] at hn
  obtain ⟨i,hi,hr⟩ : ∃ i ∈ T, T.card ≤ R i := by
    by_contra! hsmall
    have hsub : T.image R ⊆ Ico 1 T.card := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_Ico.mpr ⟨h.rank i hi,hsmall i hi⟩
    have hc := card_le_card hsub
    rw [card_image_of_injOn h.inj, Nat.card_Ico] at hc
    omega
  have hm : max k 1 ≤ R i := by omega
  have hb := (h.big i hi).trans (card_union_le _ _)
  rw [he,card_both] at hb
  obtain ⟨v,hi',hv⟩ : ∃ v : Vert r, v.1 = i ∧ 2 * max k 1 + b i ≤ 2 * (L v).card := by
    rcases le_total (L (i,0)).card (L (i,1)).card with h₁|h₁
    · exact ⟨(i,1),rfl,by omega⟩
    · exact ⟨(i,0),rfl,by omega⟩
  have hvA := h.intact (mem_both.mpr (hi' ▸ hi : v.1 ∈ T))
  refine ⟨v,hvA,hi' ▸ hi,hf v hvA,?_⟩
  rw [hi']
  have hp : (0 : ℚ) < R i := by exact_mod_cast h.rank i hi
  have hu' : 2 * ((max k 1 : ℕ) : ℚ) + b i ≤ 2 * ((L v).card : ℚ) := by exact_mod_cast hv
  have hc : ((max k 1 : ℕ) : ℚ) ≤ R i := by exact_mod_cast hm
  unfold bonus
  rw [mul_add,mul_one,← mul_div_assoc]
  have hl : ((max k 1 : ℕ) : ℚ) * b i / (2 * R i) ≤ b i / (2:ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℚ) (b i))]
  linarith

end PairLists

namespace PairLists
open Finset

variable {r k : ℕ} {S T : Finset (Fin r)} {A : Finset (Vert r)}
  {L : Vert r → Finset ℕ} {b R : Fin r → ℕ}

def Move (A : Finset (Vert r)) (L : Vert r → Finset ℕ) (k : ℕ)
    (T : Finset (Fin r)) (b R : Fin r → ℕ) : Prop :=
  ∃ (v : Vert r) (_ : v ∈ A) (A' : Finset (Vert r)) (S : Finset (Fin r)) (p : ℕ),
    A' ⊆ A.erase v ∧
    (∀ c ∈ L v, Ready A' (dropColor L c) (k-1) S b R) ∧
    (max k 1 : ℕ) * weight b R T ≤ (p : ℚ) * (L v).card * weight b R S ∧
    p * (reps (insert v A') L).card ≤ (reps A L).card

lemma Ready.one (h : Ready A L k T b R) {v : Vert r} (hv : v ∈ A) (hf : free A L v)
    (hp : (max k 1 : ℕ) * weight b R T ≤ ((L v).card : ℚ) * weight b R (T.erase v.1)) :
    Move A L k T b R := by
  refine ⟨v,hv,A.erase v,T.erase v.1,1,Subset.rfl,?_,by simpa using hp,by simp [hv]⟩
  apply h.next hv hf Subset.rfl (erase_subset _ _)
  · have hs := h.size
    have hc := card_le_card h.intact
    rw [card_both] at hc
    have := card_le_card (erase_subset v.1 T)
    have := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
    rw [card_erase_of_mem hv]
    omega
  · intro w hw
    obtain ⟨hn,hi⟩ := mem_erase.mp (mem_both.mp hw)
    exact mem_erase.mpr ⟨fun e => hn (congrArg Prod.fst e),h.intact (mem_both.mpr hi)⟩

lemma Ready.plain (h : Ready A L k T b R) {v : Vert r} (hv : v ∈ A) (hf : free A L v)
    (hu : v.1 ∉ T) : Move A L k T b R := by
  apply h.one hv hf
  rw [erase_eq_of_notMem hu]
  have hm := h.hall {v} (singleton_subset_iff.mpr hv)
  simp at hm
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast max_le (h.many v hv) (show 1 ≤ (L v).card from card_pos.mpr hm))
    (weight_pos _ _ _).le

lemma Ready.tight (h : Ready A L k T b R) {v : Vert r} (hv : v ∈ A) (hf : free A L v)
    (ht : v.1 ∈ T) {U : Finset (Vert r)} (hu : U ⊆ A)
    (hvU : v ∈ U) (hu' : U.card = (U.biUnion L).card) : Move A L k T b R := by
  have hw : mate v ∈ A := h.intact (mem_both.mpr ht)
  have he : v ∈ A.erase (mate v) := mem_erase.mpr ⟨(mate_ne v).symm,hv⟩
  let A' := (A.erase (mate v)).erase v
  have ha : A' ⊆ A.erase v := erase_subset_erase _ (erase_subset _ _)
  have hp := h.pos _ ht
  refine ⟨v,hv,A',T.erase v.1,b v.1+1,ha,?_,?_,?_⟩
  · apply h.next hv hf ha (erase_subset _ _)
    · have hsize := h.size
      have hc := card_le_card h.intact
      rw [card_both] at hc
      unfold A'
      rw [card_erase_of_mem he,card_erase_of_mem hw,card_erase_of_mem ht]
      have := card_pos.mpr (show T.Nonempty from ⟨v.1,ht⟩)
      omega
    · intro w hx
      obtain ⟨hn,hi⟩ := mem_erase.mp (mem_both.mp hx)
      exact mem_erase.mpr ⟨fun e => hn (congrArg Prod.fst e),
        mem_erase.mpr ⟨fun e => hn (show w.1 = (mate v).1 from congrArg Prod.fst e),h.intact (mem_both.mpr hi)⟩⟩
  · rw [weight_eq ht, ← mul_assoc, mul_comm ((max k 1 : ℕ) : ℚ)]
    have hr : (1:ℚ) ≤ R v.1 := by exact_mod_cast h.rank _ ht
    have hb : bonus b R v.1 ≤ ((b v.1 + 1 : ℕ) : ℚ) := by
      unfold bonus
      push_cast
      rw [add_comm]
      apply add_le_add_left
      exact div_le_self (by positivity) (by linarith)
    have hm := h.hall {v} (singleton_subset_iff.mpr hv)
    simp at hm
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb (by exact_mod_cast max_le (h.many v hv) (show 1 ≤ (L v).card from card_pos.mpr hm)) (by positivity) (by positivity))
      (weight_pos _ _ _).le
  · unfold A'
    rw [insert_erase he]
    apply reserve_partner hu hvU hu' hw hp
    rw [cover_mate]
    exact le_trans (Nat.add_le_add_right (le_max_left _ _) _) (h.big _ ht)

lemma Ready.move (h : Ready A L k T b R) (hne : A.Nonempty) : Move A L k T b R := by
  rcases hall_dichotomy h.hall with hf|⟨v,hv,hf,U,hu,hvU,hu'⟩
  · by_cases hall : ∀ v ∈ A, v.1 ∈ T
    · obtain ⟨v,hv,ht,hf,hp⟩ := h.pick hne hf hall
      apply h.one hv hf
      rw [weight_eq ht, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (weight_pos _ _ _).le
    · push Not at hall
      obtain ⟨v,hv,hu⟩ := hall
      exact h.plain hv (hf v hv) hu
  · by_cases ht : v.1 ∈ T
    · exact h.tight hv hf ht hu hvU hu'
    · exact h.plain hv hf ht

/-- A weighted version of the factorial bound for systems of distinct representatives. -/
lemma weighted_hall (h : Ready A L k T b R) :
    (k.factorial : ℚ) * weight b R T ≤ (reps A L).card := by
  induction A using Finset.strongInductionOn generalizing L k T with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|hne
    · subst A
      have hs := h.size
      simp only [card_empty, nonpos_iff_eq_zero, Nat.add_eq_zero_iff,card_eq_zero] at hs
      rw [hs.1,hs.2,reps_empty]
      simp [weight]
    obtain ⟨v,hv,A',S,p,ha,hn,hw,hc⟩ := h.move hne
    have hsub : A' ⊂ A := Finset.ssubset_of_subset_of_ssubset ha (erase_ssubset hv)
    have hsum : ((L v).card : ℚ) * ((k-1).factorial * weight b R S) ≤
        (reps (insert v A') L).card := by
      rw [reps_first A' L (show v ∉ A' from fun x => notMem_erase _ _ (ha x)),Nat.cast_sum,
        ← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun c hcv => ih A' hsub (hn c hcv)
    have fac : k.factorial = max k 1 * (k-1).factorial := by
      cases k <;> simp [Nat.factorial_succ]
    calc
      _ = ((max k 1 : ℕ) : ℚ) * weight b R T * (k-1).factorial := by
        rw [fac, Nat.cast_mul]; ring
      _ ≤ (p : ℚ) * (L v).card * weight b R S * (k-1).factorial :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = (p : ℚ) * (((L v).card : ℚ) * ((k-1).factorial * weight b R S)) := by ring
      _ ≤ (p : ℚ) * (reps (insert v A') L).card := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := by exact_mod_cast hc

end PairLists

namespace PairLists
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

def crop (A : Finset α) (f : α → ℕ) := fun x => if x ∈ A then f x else 0
def removeInk (L : α → Finset ℕ) (D : Finset ℕ) := fun x => L x \ D

lemma crop_rep {A C : Finset α} {L : α → Finset ℕ} {f : α → ℕ}
    (h : A ⊆ C) (hf : f ∈ reps C L) : crop A f ∈ reps A L := by
  obtain ⟨hl,_,hi⟩ := mem_reps.mp hf
  refine mem_reps.mpr ⟨fun x hx => by simpa [crop,hx] using hl x (h hx),
    fun x hx => by simp [crop,hx],?_⟩
  intro x hx y hy he
  have hxa : x ∈ A := hx
  have hya : y ∈ A := hy
  exact hi (h hx) (h hy) (by simpa only [crop, if_pos hxa, if_pos hya] using he)

lemma join_reps (A B : Finset α) (L : α → Finset ℕ) (hab : Disjoint A B) :
    (reps (A ∪ B) L).card =
      ∑ f ∈ reps A L, (reps B (removeInk L (A.image f))).card := by
  classical
  rw [← card_sigma]
  symm
  let merge (p : (_ : α → ℕ) × (α → ℕ)) (x : α) := if x ∈ A then p.1 x else p.2 x
  refine card_bij (fun p _ => merge p) ?_ ?_ ?_
  · rintro ⟨f,g⟩ hp
    obtain ⟨hf,hg⟩ := mem_sigma.mp hp
    obtain ⟨hfl,hfz,hfi⟩ := mem_reps.mp hf
    obtain ⟨hgl,hgz,hgi⟩ := mem_reps.mp hg
    have eq (x) (hx : x ∈ B) : x ∉ A := fun h => disjoint_left.mp hab h hx
    refine mem_reps.mpr ⟨?_,?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · simpa only [merge, if_pos hx] using hfl x hx
      · simpa only [merge, if_neg (eq x hx)] using (mem_sdiff.mp (hgl x hx)).1
    · intro x hx
      simp only [mem_union,not_or] at hx
      simpa [merge,hx.1] using hgz x hx.2
    · intro x hx y hy he
      simp only [merge] at he
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · rw [if_pos hx, if_pos hy] at he
        exact hfi hx hy he
      · rw [if_pos hx, if_neg (eq y hy)] at he
        exact False.elim ((mem_sdiff.mp (hgl y hy)).2 (mem_image.mpr ⟨x,hx,he⟩))
      · rw [if_neg (eq x hx), if_pos hy] at he
        exact False.elim ((mem_sdiff.mp (hgl x hx)).2 (mem_image.mpr ⟨y,hy,he.symm⟩))
      · rw [if_neg (eq x hx), if_neg (eq y hy)] at he
        exact hgi hx hy he
  · rintro ⟨f,g⟩ hp ⟨f',g'⟩ hp' he
    obtain ⟨hf,hg⟩ := mem_sigma.mp hp
    obtain ⟨hf',hg'⟩ := mem_sigma.mp hp'
    have hff : f = f' := by
      funext x
      by_cases hx : x ∈ A
      · simpa [merge,hx] using congrFun he x
      · exact ((mem_reps.mp hf).2.1 x hx).trans ((mem_reps.mp hf').2.1 x hx).symm
    have hgg : g = g' := by
      funext x
      by_cases hx : x ∈ B
      · have hn : x ∉ A := fun h => disjoint_left.mp hab h hx
        simpa [merge,hn] using congrFun he x
      · exact ((mem_reps.mp hg).2.1 x hx).trans ((mem_reps.mp hg').2.1 x hx).symm
    rw [hff,hgg]
  · intro f hf
    have ha := crop_rep (subset_union_left (s₂ := B)) hf
    have hb := crop_rep (subset_union_right (s₁ := A)) hf
    have hb' : crop B f ∈ reps B (removeInk L (A.image (crop A f))) := by
      refine mem_reps.mpr ⟨fun x hx => mem_sdiff.mpr ⟨(mem_reps.mp hb).1 x hx,?_⟩,
        (mem_reps.mp hb).2⟩
      intro hx'
      obtain ⟨y,hy,he⟩ := mem_image.mp hx'
      have e : y = x := (mem_reps.mp hf).2.2 (mem_union_left _ hy)
        (mem_union_right _ hx) (by simpa only [crop,if_pos hy,if_pos hx] using he)
      exact disjoint_left.mp hab hy (e ▸ hx)
    refine ⟨⟨crop A f,crop B f⟩,mem_sigma.mpr ⟨ha,hb'⟩,?_⟩
    funext x
    by_cases h : x ∈ A ∪ B
    · rcases mem_union.mp h with h|h
      · simp [merge,crop,h]
      · have hn : x ∉ A := fun ha => disjoint_left.mp hab ha h
        simp [merge,crop,h,hn]
    · have h' : x ∉ A := fun hx => h (mem_union_left _ hx)
      have h'' : x ∉ B := fun hx => h (mem_union_right _ hx)
      simp [merge,crop,h',h'',(mem_reps.mp hf).2.1 x h]

lemma reps_uniform (A : Finset α) (C : Finset ℕ) :
    (reps A (fun _ => C)).card = C.card.descFactorial A.card := by
  induction A using Finset.induction_on with
  | empty => simp [reps_empty]
  | @insert x A hx ih =>
    rw [reps_last _ _ hx, card_insert_of_notMem hx, Nat.descFactorial_succ]
    have h (f) (hf : f ∈ reps A (fun _ => C)) : (C \ A.image f).card = C.card - A.card := by
      rw [card_sdiff_of_subset (show A.image f ⊆ C by
        intro c hc
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
        exact (mem_reps.mp hf).1 i hi),reps_image hf]
    rw [sum_const_nat h,ih,mul_comm]

lemma card_sdiff_bound (X D : Finset ℕ) : X.card ≤ (X \ D).card + D.card := by
  have hh : X ⊆ X \ D ∪ D := by
    intro x hx
    by_cases h : x ∈ D <;> simp [h,hx]
  exact (card_le_card hh).trans (card_union_le _ _)

end PairLists

namespace PairLists
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Number of ways to select j rows and choose different allowed labels for them. -/
noncomputable def rook (S : Finset α) (M : α → Finset ℕ) (j : ℕ) : ℕ :=
  ∑ A ∈ S.powersetCard j, (reps A M).card

variable {S : Finset α} {M : α → Finset ℕ} {U : Finset ℕ}

lemma rook_zero (S : Finset α) (M : α → Finset ℕ) : rook S M 0 = 1 := by
  simp [rook, powersetCard_zero, reps_empty]

lemma rook_top (S : Finset α) (M : α → Finset ℕ) : rook S M S.card = (reps S M).card := by
  simp [rook,powersetCard_self]

lemma rook_large (S : Finset α) (M : α → Finset ℕ) {j : ℕ} (hj : S.card < j) : rook S M j = 0 := by
  simp [rook,powersetCard_eq_empty.mpr hj]

lemma rep_add_max {x : α} (hx : x ∉ S) (h : ∀ i ∈ S, M i ⊆ M x) :
    (reps (insert x S) M).card = ((M x).card - S.card) * (reps S M).card := by
  rw [reps_last S M hx, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  have hi : S.image f ⊆ M x := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact h i hi ((mem_reps.mp hf).1 i hi)
  rw [card_sdiff_of_subset hi, reps_image hf]

lemma rook_insert {x : α} (hx : x ∉ S) (M : α → Finset ℕ) (j : ℕ) :
    rook (insert x S) M (j+1) = rook S M (j+1) +
      ∑ A ∈ S.powersetCard j, (reps (insert x A) M).card := by
  unfold rook
  rw [powersetCard_succ_insert hx, sum_union, sum_image]
  · intro A hA B hB he
    have ha : x ∉ A := fun h => hx ((mem_powersetCard.mp hA).1 h)
    have hb : x ∉ B := fun h => hx ((mem_powersetCard.mp hB).1 h)
    simpa [ha,hb] using congrArg (fun Z : Finset α => Z.erase x) he
  · rw [disjoint_left]
    intro A hA h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))

lemma rook_insert_max {x : α} (hx : x ∉ S) (h : ∀ i ∈ S, M i ⊆ M x) (j : ℕ) :
    rook (insert x S) M (j+1) = rook S M (j+1) +
      ((M x).card - j) * rook S M j := by
  rw [rook_insert hx]
  congr 1
  unfold rook
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
  rw [rep_add_max (show x ∉ A from fun h => hx (ha h)) (fun i hi => h i (ha hi)),hc]

lemma rook_insert_le {x : α} (hx : x ∉ S) (h : ∀ i ∈ insert x S, M i ⊆ U) (j : ℕ) :
    rook (insert x S) M (j+1) ≤ rook S M (j+1) + (U.card - j) * rook S M j := by
  rw [rook_insert hx]
  apply Nat.add_le_add_left
  unfold rook
  rw [mul_sum]
  apply sum_le_sum
  intro A hA
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
  rw [reps_last A M (show x ∉ A from fun hh => hx (ha hh)),mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro f hf
  have hi : A.image f ⊆ U := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact h i (mem_insert_of_mem (ha hi)) ((mem_reps.mp hf).1 i hi)
  refine (card_le_card (sdiff_subset_sdiff (h x (mem_insert_self _ _)) Subset.rfl)).trans_eq ?_
  rw [card_sdiff_of_subset hi,reps_image hf,hc]

lemma sum_rook_erase (S : Finset α) (M : α → Finset ℕ) (j : ℕ) :
    ∑ i ∈ S, rook (S.erase i) M j = (S.card-j) * rook S M j := by
  classical
  have he (i : α) : (S.erase i).powersetCard j = (S.powersetCard j).filter (fun A => i ∉ A) := by
    ext A
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨h,hc⟩
      exact ⟨⟨h.trans (erase_subset _ _),hc⟩,fun hi => notMem_erase i S (h hi)⟩
    · rintro ⟨⟨h,hc⟩,hi⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction,h hx⟩,hc⟩
  simp only [rook,he,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,card_sdiff_of_subset hs,hc,smul_eq_mul]

/-- Mark one chosen row and forget its label. There are at most |U|−j
unused labels for the forgotten row. -/
lemma mark_rook (h : ∀ i ∈ S, M i ⊆ U) (j : ℕ) :
    (j+1) * rook S M (j+1) ≤ (S.card-j) * (U.card-j) * rook S M j := by
  by_cases hj : S.card < j+1
  · rw [rook_large S M hj, mul_zero]; exact Nat.zero_le _
  have he : ∑ _i ∈ S, rook S M (j+1) ≤
      ∑ i ∈ S, (rook (S.erase i) M (j+1) + (U.card-j) * rook (S.erase i) M j) := by
    apply sum_le_sum
    intro i hi
    have h' : ∀ x ∈ insert i (S.erase i), M x ⊆ U := by rwa [insert_erase hi]
    simpa only [insert_erase hi] using rook_insert_le (notMem_erase i S) h' j
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_rook_erase,sum_rook_erase] at he
  rw [show S.card * rook S M (j+1) =
    (S.card-(j+1)) * rook S M (j+1) + (j+1) * rook S M (j+1) by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]] at he
  exact (Nat.le_of_add_le_add_left he).trans_eq (by ring)

lemma mark_extension {x : α} (hx : x ∉ S) (h : ∀ i ∈ S, M i ⊆ M x)
    {j : ℕ} (hj : j ≤ S.card) :
    (j+1) * rook (insert x S) M (j+1) ≤
      (S.card+1) * ((M x).card-j) * rook S M j := by
  rw [rook_insert_max hx h, mul_add]
  refine (Nat.add_le_add_right (mark_rook h j) _).trans_eq ?_
  rw [show S.card+1 = S.card-j+(j+1) by omega]
  ring

end PairLists

namespace PairLists
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

def fill (q s j : ℕ) := (q-j).descFactorial (2*(s-j))

/-- Uniform count on s pairs with specified allowable labels for repetitions.
The j repeated labels are assigned first. Every other vertex gets a distinct label. -/
noncomputable def mass (S : Finset α) (M : α → Finset ℕ) (q : ℕ) : ℕ :=
  ∑ j ∈ range (S.card+1), rook S M j * fill q S.card j

variable {S : Finset α} {M : α → Finset ℕ} {q s j : ℕ}

lemma fill_up (hj : j ≤ s) :
    fill q (s+1) j = ((q-j)-2*(s-j)-1) * ((q-j)-2*(s-j)) * fill q s j := by
  unfold fill
  rw [show 2*(s+1-j) = 2*(s-j)+1+1 by omega, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.sub_add_eq, mul_assoc]

lemma fill_diag (hj : j ≤ s) (hq : 2*s+2 ≤ q) :
    (q-j) * fill q (s+1) (j+1) = (q-2*s+j) * fill q s j := by
  have he := Nat.succ_descFactorial (q-(j+1)) (2*(s-j))
  rw [show q-(j+1)+1 = q-j by omega,show q-j-2*(s-j) = q-2*s+j by omega] at he
  unfold fill
  rw [Nat.add_sub_add_right]
  exact he.symm

lemma fill_mark (hj : j < s) (hq : 2*s+2 ≤ q) :
    (q-j) * ((q-2*s+j+1) * fill q s (j+1)) = fill q s j := by
  have he := Nat.succ_descFactorial_succ (q-(j+1)) (2*(s-(j+1))+1)
  rw [show q-(j+1)+1 = q-j by omega,show 2*(s-(j+1))+1+1 = 2*(s-j) by omega,
    Nat.descFactorial_succ (q-(j+1)),show q-(j+1) - 2*(s-(j+1)) = q-2*s+j+1 by omega] at he
  exact he.symm

lemma mass_insert {i : α} (hi : i ∉ S) (hm : ∀ t ∈ S, M t ⊆ M i) (q : ℕ) :
    mass (insert i S) M q =
      (∑ j ∈ range (S.card+1), rook S M j * fill q (S.card+1) j) +
      ∑ j ∈ range (S.card+1), ((M i).card-j) * rook S M j * fill q (S.card+1) (j+1) := by
  unfold mass
  rw [card_insert_of_notMem hi, sum_range_succ' (fun j => rook (insert i S) M j * _)]
  simp only [rook_insert_max hi hm, add_mul, sum_add_distrib, rook_zero]
  have h : (∑ j ∈ range (S.card+1), rook S M (j+1) * fill q (S.card+1) (j+1)) +
      rook S M 0 * fill q (S.card+1) 0 =
      ∑ j ∈ range (S.card+1), rook S M j * fill q (S.card+1) j := by
    rw [← sum_range_succ' (fun j => rook S M j * fill q (S.card+1) j),
      sum_range_succ _ (S.card+1), rook_large S M (Nat.lt_succ_self _), zero_mul, add_zero]
  rw [rook_zero] at h
  rw [← h]
  ac_rfl

/-- On adding a pair, charge the extra options arising from previously repeated
labels to ways of splitting one old pair in either orientation. -/
lemma mark_charge {i : α} (hm : ∀ t ∈ S, M t ⊆ M i)
    (hj : j ≤ S.card) (hq : 2*S.card+2 ≤ q) :
    2 * (j+1) * (q-2*S.card+j+1) * rook S M (j+1) * fill q S.card (j+1) +
      ((M i).card-j) * rook S M j * fill q (S.card+1) (j+1) ≤
      (M i).card * (rook S M j * fill q S.card j) := by
  have hw : (q-j) * (2 * (j+1) * (q-2*S.card+j+1) * rook S M (j+1) * fill q S.card (j+1)) ≤
      2 * ((S.card-j) * ((M i).card-j) * rook S M j) * fill q S.card j := by
    rcases hj.eq_or_lt with he|hl
    · subst j
      rw [rook_large S M (Nat.lt_succ_self _)]
      simp
    · calc
        _ = 2 * ((j+1) * rook S M (j+1)) * ((q-j) * ((q-2*S.card+j+1) * fill q S.card (j+1))) :=
          by ring
        _ ≤ _ := by
          rw [fill_mark hl hq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mark_rook hm j))
  apply le_of_mul_le_mul_left _ (show 0 < q-j by omega)
  rw [mul_add]
  refine (Nat.add_le_add_right hw _).trans ?_
  calc
    _ = (2 * (S.card-j) + (q-2*S.card+j)) *
        (((M i).card-j) * (rook S M j * fill q S.card j)) := by
      nth_rw 1 [mul_left_comm (q-j) (((M i).card-j)*rook S M j)]
      rw [fill_diag hj hq]
      ring
    _ ≤ _ := by
      rw [show 2*(S.card-j)+(q-2*S.card+j) = q-j by omega]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

lemma mass_step {i : α} (hi : i ∉ S) (hm : ∀ t ∈ S, M t ⊆ M i)
    (hq : 2*S.card+2 ≤ q) :
    mass (insert i S) M q ≤
      ((q-2*S.card) * (q-2*S.card-1) + (M i).card) * mass S M q := by
  let m := q-2*S.card
  let g (j : ℕ) := 2*j*(m+j)*rook S M j*fill q S.card j
  have hshift : ∑ j ∈ range (S.card+1), g j = ∑ j ∈ range (S.card+1), g (j+1) := by
    have e := sum_range_succ' g (S.card+1)
    rw [sum_range_succ g (S.card+1)] at e
    simpa [g,rook_large S M (Nat.lt_succ_self _)] using e
  have ha : (∑ j ∈ range (S.card+1), rook S M j * fill q (S.card+1) j) ≤
      m*(m-1)*mass S M q + ∑ j ∈ range (S.card+1), g j := by
    rw [mass, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ S.card := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [fill_up hj', show q-j-2*(S.card-j) = m+j by unfold m; omega]
    have hm' : m = m-1+1 := by unfold m; omega
    have hl : (m+j-1)*(m+j) ≤ m*(m-1)+2*j*(m+j) := by
      rw [show m+j-1 = m-1+j by omega]
      nlinarith
    unfold g
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)) ?_
    exact le_of_eq (by ring)
  rw [mass_insert hi hm,add_mul]
  refine (Nat.add_le_add_right ha _).trans ?_
  rw [hshift,add_assoc]
  apply Nat.add_le_add_left
  rw [← sum_add_distrib, mass, mul_sum]
  exact sum_le_sum fun j hj => mark_charge hm (Nat.lt_succ_iff.mp (mem_range.mp hj)) hq

end PairLists

namespace PairLists
open Finset

variable {r q h d j p x t : ℕ} {S H T : Finset (Fin r)} {M : Fin r → Finset ℕ}

def nested (S : Finset (Fin r)) (M : Fin r → Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, M i ⊆ M j ∨ M j ⊆ M i

lemma nested.sub {A : Finset (Fin r)} (hn : nested S M) (ha : A ⊆ S) : nested A M :=
  fun i hi j hj => hn i (ha hi) j (ha hj)

lemma nested.last (hn : nested S M) (hs : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, M j ⊆ M i := by
  obtain ⟨i,hi,he⟩ := exists_max_image S (fun j => (M j).card) hs
  refine ⟨i,hi,fun j hj => ?_⟩
  rcases hn i hi j hj with h|h
  · exact (eq_of_subset_of_card_le h (he j hj)).symm.subset
  · exact h

def extra (d : ℕ) (M : Fin r → Finset ℕ) (i : Fin r) := (M i).card - d

noncomputable def scaled (S : Finset (Fin r)) (M : Fin r → Finset ℕ) (q p : ℕ) : ℚ :=
  (rook S M p : ℚ) * p.factorial * (q-p).factorial

lemma scaled_nonneg (S : Finset (Fin r)) (M : Fin r → Finset ℕ) (q p : ℕ) :
    0 ≤ scaled S M q p := by unfold scaled; positivity

/-- At the next insertion, a deficit q−x is divided by at most 2(h+l).
This is the same factor earned by a large union in weighted Hall. -/
lemma deficit {l : ℕ} (ht : 0 < l) (hk : q = 2*h+d) (hx : x ≤ q) (hp : p < q)
    (hu : q-p ≤ 2*(h+l)) :
    ((x-p : ℕ) : ℚ) * ((h+l : ℕ) : ℚ) ≤
      ((q-p : ℕ) : ℚ) * (l : ℚ) * (1 + ((x-d : ℕ) : ℚ) / (2*l)) := by
  have he : 2 * (h+l) = 2*l + 2*h := by ring
  have h₀ : (0 : ℚ) < l := by exact_mod_cast ht
  have h₁ : 2 * (x-p) * (h+l) ≤ (q-p) * (2*l+(x-d)) := by
    by_cases hxp : x ≤ p
    · simp [Nat.sub_eq_zero_of_le hxp]
    have hxp' : q-p = (x-p)+(q-x) := by omega
    have hh : 2*(h+l) ≤ 2*l+(x-d)+(q-x) := by omega
    have hz := Nat.mul_le_mul_left (q-p) hh
    have hy := Nat.mul_le_mul_left (q-x) hu
    have hz' : (q-p) * (2*(h+l)) = ((x-p)+(q-x)) * (2*(h+l)) := by rw [← hxp']
    nlinarith only [hz,hy,hz']
  have h₂ : (2 : ℚ) * ((x-p : ℕ) : ℚ) * ((h+l : ℕ) : ℚ) ≤
      ((q-p : ℕ) : ℚ) * (2*l+((x-d : ℕ) : ℚ)) := by exact_mod_cast h₁
  rw [show ((q-p : ℕ) : ℚ) * (l : ℚ) * (1 + ((x-d : ℕ) : ℚ) / (2*l)) =
    ((q-p : ℕ) : ℚ) * (2*l+((x-d : ℕ) : ℚ))/2 by field_simp]
  linarith

lemma scaled_mark {i : Fin r} (hi : i ∉ S) (hm : ∀ a ∈ S, M a ⊆ M i)
    (hj : p ≤ S.card) (hp : p < q) :
    scaled (insert i S) M q (p+1) * ((q-p : ℕ) : ℚ) ≤
    scaled S M q p * ((S.card+1 : ℕ) : ℚ) * (((M i).card-p : ℕ) : ℚ) := by
  have h := mark_extension hi hm hj
  have he : (q-p).factorial = (q-p) * (q-(p+1)).factorial := by
    simpa only [show q-(p+1)+1 = q-p by omega] using Nat.factorial_succ (q-(p+1))
  have hh : rook (insert i S) M (p+1) * (p+1).factorial * (q-(p+1)).factorial * (q-p) ≤
      rook S M p * p.factorial * (q-p).factorial * (S.card+1) * ((M i).card-p) := by
    rw [Nat.factorial_succ p,he]
    convert Nat.mul_le_mul_right (p.factorial * ((q-(p+1)).factorial * (q-p))) h using 1 <;> ring
  unfold scaled
  exact_mod_cast hh

lemma scaled_step {i : Fin r} (hi : i ∉ S) (hm : ∀ a ∈ S, M a ⊆ M i)
    (hs : S.card = h+t) (hqt : q = 2*h+d) (hxt : (M i).card ≤ q) (ht : t < d) (hj : j ≤ h) :
    scaled (insert i S) M q (j+t+1) * ((h+(d-t) : ℕ) : ℚ) ≤
      scaled S M q (j+t) * ((h+t+1 : ℕ) : ℚ) * ((d-t : ℕ) : ℚ) *
       (1 + ((extra d M i : ℕ) : ℚ) / (2 * ((d-t : ℕ) : ℚ))) := by
  have hp : j+t < q := by omega
  have h₁ := scaled_mark hi hm (show j+t ≤ S.card by omega) hp
  rw [hs] at h₁
  have h₂ := deficit (show 0 < d-t by omega) hqt hxt hp (by omega)
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((q-(j+t) : ℕ) : ℚ) by
    exact_mod_cast (show 0 < q-(j+t) by omega))
  unfold extra
  refine le_trans (le_of_eq (mul_right_comm _ _ _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (scaled_nonneg S M q (j+t)) (Nat.cast_nonneg (α := ℚ) (h+t+1)))
  convert h₃ using 1 <;> ring

end PairLists

namespace PairLists
open Finset

variable {r q h d j p x t : ℕ} {S H T : Finset (Fin r)} {M : Fin r → Finset ℕ}

def ratio (h d t : ℕ) : ℚ := ((h+t).factorial : ℚ) * (h+(d-t)).factorial * d.factorial /
    ((h.factorial : ℚ) * (h+d).factorial * (d-t).factorial)

lemma ratio_zero (h d : ℕ) : ratio h d 0 = 1 := by
  simp only [ratio, Nat.add_zero, Nat.sub_zero]
  exact div_self (by positivity)

lemma ratio_end (h d : ℕ) : ratio h d d = d.factorial := by
  simp only [ratio, Nat.sub_self, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp

lemma ratio_step (h : ℕ) (ht : t < d) :
    ratio h d (t+1) * ((h+(d-t) : ℕ) : ℚ) =
    ratio h d t * ((h+t+1 : ℕ) : ℚ) * ((d-t : ℕ) : ℚ) := by
  have he : (d-t).factorial = (d-t) * (d-(t+1)).factorial := by
    simpa only [show d-(t+1)+1 = d-t by omega] using Nat.factorial_succ (d-(t+1))
  have he' : (h+(d-t)).factorial = (h+(d-t)) * (h+(d-(t+1))).factorial := by
    simpa only [show h+(d-(t+1))+1 = h+(d-t) by omega] using Nat.factorial_succ (h+(d-(t+1)))
  have hp : (0 : ℚ) < ((d-t : ℕ) : ℚ) := by exact_mod_cast (show 0 < d-t by omega)
  unfold ratio
  rw [← Nat.add_assoc h t 1, Nat.factorial_succ (h+t),he,he', Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul]
  field_simp

lemma weight_update (T : Finset (Fin r)) (b R : Fin r → ℕ) {i : Fin r} (hi : i ∉ T)
    (v : ℕ) : weight b (Function.update R i v) (insert i T) =
      (1 + (b i : ℚ) / (2 * v)) * weight b R T := by
  unfold weight
  rw [prod_insert hi]
  congr 1
  · simp [bonus]
  · refine prod_congr rfl fun j hj => ?_
    have h : j ≠ i := by rintro rfl; contradiction
    simp [bonus,Function.update_of_ne h]

/-- Insert the tail in increasing order of the repetition lists. The successive
ranks are d, d−1, ..., 1, and the factors other than the bonuses telescope. -/
lemma rank_tail (ht : T.card ≤ d) (hd : Disjoint H T) (hq : q = 2*H.card + d)
    (hn : nested T M) (hle : ∀ i ∈ H, ∀ j ∈ T, M i ⊆ M j)
    (hx : ∀ i ∈ T, (M i).card ≤ q) :
    ∃ R : Fin r → ℕ, (∀ i ∈ T, d-T.card < R i) ∧ Set.InjOn R (↑T : Set (Fin r)) ∧
      ∀ j ≤ H.card, scaled (H ∪ T) M q (j+T.card) ≤
        scaled H M q j * ratio H.card d T.card * weight (extra d M) R T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|hne
    · subst T
      refine ⟨fun _ => 1,?_⟩
      simp [weight,ratio_zero]
    obtain ⟨i,hi,hm⟩ := hn.last hne
    let V := T.erase i
    have hv : V ⊆ T := erase_subset _ _
    have hs : V ⊂ T := erase_ssubset hi
    have he : T.card = V.card + 1 := (card_erase_add_one hi).symm
    have hlt : V.card < d := by omega
    obtain ⟨R,hr,hinj,hw⟩ := ih V hs hlt.le (hd.mono_right hv)
      (hn.sub hv) (fun u hu w h => hle u hu w (hv h)) (fun w h => hx w (hv h))
    let l := d - V.card
    let R' := Function.update R i l
    have hn' : i ∉ V := notMem_erase _ _
    have e : insert i V = T := insert_erase hi
    have hR : ∀ u ∈ V, R' u = R u := fun u hu =>
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hie : R' i = l := Function.update_self _ _ _
    refine ⟨R',?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp (show u ∈ insert i V by rwa [e]) with rfl|hu
      · rw [hie]; unfold l; omega
      · rw [hR u hu]
        have := hr u hu
        omega
    · intro u hu v hv' h
      rw [← e] at hu hv'
      rcases mem_insert.mp hu with hu|hu <;> rcases mem_insert.mp hv' with hv'|hv'
      · exact hu.trans hv'.symm
      · rw [hu,hie,hR v hv'] at h
        exact False.elim ((hr v hv').ne h)
      · rw [hv',hie,hR u hu] at h
        exact False.elim ((hr u hu).ne h.symm)
      · rw [hR u hu,hR v hv'] at h
        exact hinj hu hv' h
    · intro j hj
      have hi' : i ∉ H ∪ V := by simp [hn',show i ∉ H from fun h => disjoint_left.mp hd h hi]
      have hsub : ∀ a ∈ H ∪ V, M a ⊆ M i := by
        intro a ha
        rcases mem_union.mp ha with h|h
        · exact hle a h i hi
        · exact hm a (hv h)
      have hs' := card_union_of_disjoint (hd.mono_right hv)
      have step := scaled_step hi' hsub hs' hq (hx i hi) hlt hj
      have hcard : H ∪ T = insert i (H ∪ V) := by rw [← union_insert,e]
      rw [← hcard, Nat.add_assoc j V.card 1,← he] at step
      have hh : weight (extra d M) R' T =
          (1 + ((extra d M i : ℕ) : ℚ) / (2 * l)) * weight (extra d M) R V := by
        rw [← e]
        exact weight_update V (extra d M) R hn' l
      apply le_of_mul_le_mul_right _ (show (0 : ℚ) < ((H.card+(d-V.card) : ℕ) : ℚ) by
        exact_mod_cast (show 0 < H.card+(d-V.card) by omega))
      refine step.trans ?_
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw j hj) (by positivity)) (by positivity)) (by positivity)) ?_
      rw [hh,he]
      have heq := ratio_step H.card hlt
      unfold l
      conv_rhs => rw [mul_right_comm, mul_assoc (scaled H M q j), heq]
      exact le_of_eq (by ring)

end PairLists

namespace PairLists
open Finset

variable {r q h d j p x t : ℕ} {S H T : Finset (Fin r)} {M : Fin r → Finset ℕ}

lemma scaled_as_fill (S : Finset (Fin r)) (M : Fin r → Finset ℕ) {q p a : ℕ}
    (h : q-p = a + 2*(S.card-p)) :
    scaled S M q p =
      ((rook S M p * fill q S.card p : ℕ) : ℚ) * (p.factorial * (a.factorial : ℚ)) := by
  have he := Nat.factorial_mul_descFactorial (show 2*(S.card-p) ≤ q-p by omega)
  rw [show q-p-2*(S.card-p) = a by omega] at he
  unfold scaled fill
  rw [← he,Nat.cast_mul,Nat.cast_mul]
  ring

lemma mass_tail (hd : Disjoint H T) (hq : q = 2*H.card + T.card)
    (hn : nested T M) (hle : ∀ i ∈ H, ∀ j ∈ T, M i ⊆ M j)
    (hx : ∀ i ∈ T, (M i).card ≤ q) :
    ∃ R : Fin r → ℕ, (∀ i ∈ T, 0 < R i) ∧ Set.InjOn R (↑T : Set (Fin r)) ∧
      (mass (H ∪ T) M q : ℚ) ≤
        mass H M q * ((T.card.factorial : ℚ) * weight (extra T.card M) R T) := by
  obtain ⟨R,hr,hinj,hw⟩ := rank_tail le_rfl hd hq hn hle hx
  rw [Nat.sub_self] at hr
  refine ⟨R,hr,hinj,?_⟩
  have hc := card_union_of_disjoint hd
  have hzero : (∑ j ∈ range T.card, rook (H ∪ T) M j * fill q (H ∪ T).card j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold fill
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), mul_zero]
  unfold mass
  rw [show (H ∪ T).card+1 = T.card + (H.card+1) by omega,sum_range_add,hzero,zero_add,
    Nat.cast_sum,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ H.card := by have := mem_range.mp hj; omega
  have he := hw j hj'
  rw [scaled_as_fill _ _ (show q-(j+T.card) = j + 2*((H ∪ T).card-(j+T.card)) by omega),
    scaled_as_fill _ _ (show q-j = j+T.card + 2*(H.card-j) by omega),ratio_end] at he
  rw [Nat.add_comm T.card j]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (j+T.card).factorial * (j.factorial : ℚ) by positivity)
  exact he.trans_eq (by ring)

/-- Number of ordered pairs of different colours available on one part. -/
lemma two_reps (L : Vert r → Finset ℕ) (i : Fin r) :
    (reps (both {i}) L).card + (L (i,0) ∩ L (i,1)).card =
      (L (i,0)).card * (L (i,1)).card := by
  let x : Vert r := (i,0)
  let y : Vert r := (i,1)
  have he : both {i} = insert x {y} := by
    ext v
    rcases v with ⟨a,u⟩
    fin_cases u <;> simp [mem_both,x,y]
  have hxy : x ∉ ({y} : Finset (Vert r)) := by simp [x,y]
  have one (M : Vert r → Finset ℕ) : (reps {y} M).card = (M y).card := by
    rw [← insert_empty_eq y, reps_first ∅ M (notMem_empty _)]
    simp [reps_empty]
  rw [he,reps_first _ L hxy]
  change (∑ c ∈ L x, (reps {y} (dropColor L c)).card) + (L x ∩ L y).card = (L x).card * (L y).card
  have eq : L x ∩ L y = (L x).filter (fun c => c ∈ L y) := by ext; simp
  rw [eq,card_filter,← sum_add_distrib,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro c hc
  rw [one]
  unfold dropColor
  by_cases h : c ∈ L y
  · rw [if_pos h,card_erase_add_one h]
  · simp [h]

lemma two_lower (L : Vert r → Finset ℕ) (i : Fin r) {m a : ℕ}
    (hm : 1 ≤ m) (hx : m ≤ (L (i,0)).card) (hy : m ≤ (L (i,1)).card)
    (hu : m+a ≤ (cover L i).card) :
    m*(m-1)+a ≤ (reps (both {i}) L).card := by
  unfold cover at hu
  have he := two_reps L i
  have hi := card_union_add_card_inter (L (i,0)) (L (i,1))
  have h₁ := Nat.mul_le_mul (Nat.sub_le_sub_right hx 1) (Nat.sub_le_sub_right hy 1)
  zify [hm,hm.trans hx,hm.trans hy] at h₁ ⊢
  zify at hu he hi
  nlinarith only [h₁,he,hi,hu]

lemma both_union (S T : Finset (Fin r)) : both (S ∪ T) = both S ∪ both T := by
  ext; simp [mem_both]

lemma both_disjoint (hd : Disjoint S T) : Disjoint (both S) (both T) := by
  rw [disjoint_left] at *
  exact fun _ hx hy => hd (mem_both.mp hx) (mem_both.mp hy)

lemma remove_cover (L : Vert r → Finset ℕ) (D : Finset ℕ) (i : Fin r) :
    cover (removeInk L D) i = cover L i \ D := by
  ext c
  simp only [cover,removeInk,mem_union,mem_sdiff]
  tauto

lemma head_bound (hn : nested H M) (hq : 2*H.card ≤ q) (L : Vert r → Finset ℕ)
    (hl : ∀ v ∈ both H, q ≤ (L v).card)
    (hu : ∀ i ∈ H, q + (M i).card ≤ (cover L i).card) :
    mass H M q ≤ (reps (both H) L).card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with he|hne
    · subst H
      simp [mass,fill,both,reps_empty,rook_zero]
    obtain ⟨i,hi,hm⟩ := hn.last hne
    let V := H.erase i
    have hv : V ⊆ H := erase_subset _ _
    have hs : V ⊂ H := erase_ssubset hi
    have hn' : i ∉ V := notMem_erase i H
    have he : insert i V = H := insert_erase hi
    have hc : H.card = V.card+1 := (card_erase_add_one hi).symm
    have hsub : both V ⊆ both H := fun _ h => mem_both.mpr (hv (mem_both.mp h))
    have step := mass_step hn' (fun t ht => hm t (hv ht)) (show 2*V.card+2 ≤ q by omega)
    rw [he] at step
    refine step.trans ((Nat.mul_le_mul_left _ (ih V hs (hn.sub hv) (by omega)
      (fun v h => hl v (hsub h)) (fun v h => hu v (hv h)))).trans ?_)
    have hd : Disjoint V {i} := by simp [hn']
    have hall : both H = both V ∪ both {i} := by rw [← both_union,union_singleton,he]
    rw [hall,join_reps _ _ _ (both_disjoint hd),mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f hf
    have hsize := reps_image hf
    rw [card_both] at hsize
    apply two_lower _ _ (by omega)
    · unfold removeInk
      have := hl (i,0) (mem_both.mpr hi)
      have := card_sdiff_bound (L (i,0)) ((both V).image f)
      omega
    · unfold removeInk
      have := hl (i,1) (mem_both.mpr hi)
      have := card_sdiff_bound (L (i,1)) ((both V).image f)
      omega
    · rw [remove_cover]
      have := hu i hi
      have := card_sdiff_bound (cover L i) ((both V).image f)
      omega

end PairLists

namespace PairLists
open Finset

variable {r q h d j p x t : ℕ} {S H T : Finset (Fin r)} {M : Fin r → Finset ℕ}
  {L : Vert r → Finset ℕ}

lemma choose_tail (hn : nested S M) (hd : d ≤ S.card) :
    ∃ H T, S = H ∪ T ∧ Disjoint H T ∧ T.card = d ∧ ∀ i ∈ H, ∀ j ∈ T, M i ⊆ M j := by
  induction d generalizing S with
  | zero => exact ⟨S,∅,by simp⟩
  | succ d ih =>
    obtain ⟨i,hi,hm⟩ := hn.last (card_pos.mp (by omega))
    have hc := card_erase_add_one hi
    obtain ⟨H,T,he,ht,hc',hle⟩ := ih (hn.sub (erase_subset i S)) (by omega)
    have hsub : H ∪ T ⊆ S := he ▸ erase_subset i S
    have hnot : i ∉ H ∪ T := by rw [← he]; simp
    simp only [mem_union,not_or] at hnot
    refine ⟨H,insert i T,?_,?_,?_,?_⟩
    · rw [union_insert,← he,insert_erase hi]
    · simpa [hnot.1] using ht
    · rw [card_insert_of_notMem hnot.2,hc']
    · intro u hu v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hm u (hsub (mem_union_left _ hu))
      · exact hle u hu v hv

lemma many_repeats (hq : q = 2*H.card+T.card) (hd : Disjoint H T)
    (hp : 0 < mass (H ∪ T) M q) :
    ∃ A ⊆ H ∪ T, T.card ≤ A.card ∧ (reps A M).Nonempty := by
  by_contra! h
  have he : mass (H ∪ T) M q = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases hj : j < T.card
    · have hcard := card_union_of_disjoint hd
      unfold fill
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),mul_zero]
    · have hr : rook (H ∪ T) M j = 0 := by
        apply sum_eq_zero
        intro A ha
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
        have := h A hs (by omega)
        simp_all only [not_lt,card_eq_zero]
      rw [hr,zero_mul]
  omega

lemma many_intact {A : Finset (Vert r)} (ha : A ⊆ both T) :
    A.card ≤ T.card + (T.filter fun i => (i,0) ∈ A ∧ (i,1) ∈ A).card := by
  let X := T.filter fun i => (i,0) ∈ A
  let Y := T.filter fun i => (i,1) ∈ A
  have h : A ⊆ (X ×ˢ ({0} : Finset (Fin 2))) ∪ (Y ×ˢ ({1} : Finset (Fin 2))) := by
    rintro ⟨i,u⟩ hu
    have hi : i ∈ T := mem_both.mp (ha hu)
    fin_cases u <;> simp [X,Y,hi] <;> exact hu
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  rw [card_product,card_product,card_singleton,card_singleton,mul_one,mul_one,
    ← card_union_add_card_inter] at h₁
  have he : X ∩ Y = T.filter (fun i => (i,0) ∈ A ∧ (i,1) ∈ A) := by
    ext; simp [X,Y]; tauto
  rw [he] at h₁
  exact h₁.trans (Nat.add_le_add_right
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) _)

lemma suffix_hall (hd : Disjoint H T) (hq : q = 2*H.card+T.card)
    (hn : nested T M) (hle : ∀ i ∈ H, ∀ j ∈ T, M i ⊆ M j)
    (hp : 0 < mass (H ∪ T) M q) (hl : ∀ v ∈ both T, T.card ≤ (L v).card)
    (hu : ∀ i ∈ T, T.card+(M i).card ≤ (cover L i).card) : Hall (both T) L := by
  intro A ha
  by_cases hs : A.card ≤ T.card
  · rcases A.eq_empty_or_nonempty with h|⟨v,hv⟩
    · simp [h]
    · exact hs.trans ((hl v (ha hv)).trans (card_le_card (show L v ⊆ A.biUnion L from
        fun _ h => mem_biUnion.mpr ⟨v,hv,h⟩)))
  let P := T.filter fun i => (i,0) ∈ A ∧ (i,1) ∈ A
  have hc : A.card ≤ T.card + P.card := many_intact ha
  have hpt : P ⊆ T := filter_subset _ _
  obtain ⟨i,hi,hmax⟩ := (hn.sub hpt).last (card_pos.mp (by omega))
  obtain ⟨U,hu',hw,f,hf⟩ := many_repeats hq hd hp
  have hsub : (U ∩ (H ∪ P)).image f ⊆ M i := by
    intro c hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
    have hvi := (mem_reps.mp hf).1 v hv₁
    rcases mem_union.mp hv₂ with h|h
    · exact hle v h i (hpt hi) hvi
    · exact hmax v h hvi
  have hi' := card_le_card hsub
  rw [card_image_of_injOn ((mem_reps.mp hf).2.2.mono
    (show (↑(U ∩ (H ∪ P)) : Set (Fin r)) ⊆ ↑U from inter_subset_left))] at hi'
  have hu₁ := card_le_card (union_subset hu' (show H ∪ P ⊆ H ∪ T from union_subset_union Subset.rfl hpt))
  rw [card_union_of_disjoint hd] at hu₁
  have hu₂ := card_union_add_card_inter U (H ∪ P)
  rw [card_union_of_disjoint (hd.mono_right hpt)] at hu₂
  have hm := (mem_filter.mp hi).2
  have h₃ : cover L i ⊆ A.biUnion L := union_subset
    (fun _ h => mem_biUnion.mpr ⟨_,hm.1,h⟩) (fun _ h => mem_biUnion.mpr ⟨_,hm.2,h⟩)
  have := (hu i (hpt hi)).trans (card_le_card h₃)
  omega

lemma suffix_bound {R : Fin r → ℕ} (hr : ∀ i ∈ T, 0 < R i)
    (hinj : Set.InjOn R (↑T : Set (Fin r))) (h : Hall (both T) L)
    (hl : ∀ v ∈ both T, T.card ≤ (L v).card)
    (hu : ∀ i ∈ T, T.card+(M i).card ≤ (cover L i).card) :
    (T.card.factorial : ℚ) * weight (extra T.card M) R T ≤ (reps (both T) L).card := by
  let W := T.filter fun i => T.card < (M i).card
  have hsub : W ⊆ T := filter_subset _ _
  have he : weight (extra T.card M) R W = weight (extra T.card M) R T := by
    apply prod_subset hsub
    intro i hi hn
    have hm : (M i).card ≤ T.card := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hi,hh⟩)
    simp [bonus,extra,Nat.sub_eq_zero_of_le hm]
  rw [← he]
  apply weighted_hall
  refine ⟨h,?_,hl,fun _ hv => mem_both.mpr (hsub (mem_both.mp hv)),?_,?_,
    fun i hi => hr i (hsub hi),hinj.mono hsub⟩
  · rw [card_both]
    have := card_le_card hsub
    omega
  · intro i hi
    rw [card_both]
    have := hu i (hsub hi)
    have := (mem_filter.mp hi).2
    unfold extra
    omega
  · intro i hi
    exact Nat.sub_pos_of_lt (mem_filter.mp hi).2

end PairLists

namespace PairLists
open Finset

variable {r q : ℕ} {S H T : Finset (Fin r)} {M : Fin r → Finset ℕ}
  {L : Vert r → Finset ℕ}

/-- The tail estimate applies uniformly after every possible assignment on H. -/
lemma compare_tail (hd : Disjoint H T) (hq : q = 2*H.card+T.card)
    (hn : nested (H ∪ T) M) (hle : ∀ i ∈ H, ∀ j ∈ T, M i ⊆ M j)
    (hx : ∀ i ∈ H ∪ T, (M i).card ≤ q)
    (hl : ∀ v ∈ both (H ∪ T), q ≤ (L v).card)
    (hu : ∀ i ∈ H ∪ T, q + (M i).card ≤ (cover L i).card) :
    mass (H ∪ T) M q ≤ (reps (both (H ∪ T)) L).card := by
  by_cases hp : 0 < mass (H ∪ T) M q
  · have hn' := hn.sub (show T ⊆ H ∪ T from subset_union_right)
    obtain ⟨R,hr,hinj,hm⟩ := mass_tail hd hq hn' hle (fun i hi => hx i (mem_union_right _ hi))
    rw [both_union] at hl ⊢
    have hh := head_bound (hn.sub (show H ⊆ H ∪ T from subset_union_left)) (show 2*H.card ≤ q by omega)
      L (fun v hv => hl v (mem_union_left _ hv)) (fun i hi => hu i (mem_union_left _ hi))
    let Z := (T.card.factorial : ℚ) * weight (extra T.card M) R T
    have hz : 0 ≤ Z := mul_nonneg (by positivity) (weight_pos _ _ _).le
    have h' : (mass (H ∪ T) M q : ℚ) ≤ ((reps (both H) L).card : ℚ) * Z :=
      hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hz)
    suffices he : ((reps (both H) L).card : ℚ) * Z ≤ (reps (both H ∪ both T) L).card by
      exact_mod_cast h'.trans he
    rw [join_reps _ _ _ (both_disjoint hd),Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f hf
    let D := (both H).image f
    have hc : D.card = 2 * H.card := (reps_image hf).trans (card_both _)
    have hL : ∀ v ∈ both T, T.card ≤ (removeInk L D v).card := by
      intro v hv
      have := hl v (mem_union_right _ hv)
      have := card_sdiff_bound (L v) D
      unfold removeInk
      omega
    have hU : ∀ i ∈ T, T.card+(M i).card ≤ (cover (removeInk L D) i).card := by
      intro i hi
      have := hu i (mem_union_right _ hi)
      have := card_sdiff_bound (cover L i) D
      rw [remove_cover]
      omega
    exact suffix_bound hr hinj (suffix_hall hd hq hn' hle hp hL hU) hL hU
  · omega

/-- Bounded repetitions on one common palette can be replaced by completely
distinct labels from the original pairs, provided their unions have the
corresponding extra sizes. -/
lemma sdr_domination (hn : nested S M) (hs : S.card ≤ q)
    (hx : ∀ i ∈ S, (M i).card ≤ q)
    (hl : ∀ v ∈ both S, q ≤ (L v).card)
    (hu : ∀ i ∈ S, q + (M i).card ≤ (cover L i).card) :
    mass S M q ≤ (reps (both S) L).card := by
  by_cases he : 2*S.card ≤ q
  · exact head_bound hn he L hl hu
  obtain ⟨H,T,rfl,hd,hc,hle⟩ := choose_tail hn (show 2*S.card-q ≤ S.card by omega)
  have := card_union_of_disjoint hd
  exact compare_tail hd (by omega) hn hle hx hl hu

end PairLists

namespace PairLists
open Finset

variable {r : ℕ} {S T : Finset (Fin r)} {L : Vert r → Finset ℕ}
  {B D M : Fin r → Finset ℕ} {f : Fin r → ℕ} {F g : Vert r → ℕ}

noncomputable def paints (S : Finset (Fin r)) (L : Vert r → Finset ℕ)
    (M : Fin r → Finset ℕ) : Finset (Vert r → ℕ) := by
  classical
  exact (choices (both S) L).filter fun F =>
    ∀ v ∈ both S, ∀ w ∈ both S, F v = F w → v ≠ w → v.1 = w.1 ∧ F v ∈ M v.1

lemma mem_paints : F ∈ paints S L M ↔ F ∈ choices (both S) L ∧
    ∀ v ∈ both S, ∀ w ∈ both S, F v = F w → v ≠ w → v.1 = w.1 ∧ F v ∈ M v.1 := by
  classical
  exact mem_filter

lemma paint_index (hf : F ∈ paints S L M) {v w : Vert r} (hv : v ∈ both S)
    (hw : w ∈ both S) (he : F v = F w) : v.1 = w.1 := by
  by_cases h : v = w
  · rw [h]
  · exact ((mem_paints.mp hf).2 v hv w hw he h).1

lemma paint_none (S : Finset (Fin r)) (L : Vert r → Finset ℕ) :
    paints S L (fun _ => ∅) = reps (both S) L := by
  ext F
  rw [mem_paints,mem_choices,mem_reps]
  constructor
  · rintro ⟨⟨hl,hz⟩,hp⟩
    refine ⟨hl,hz,fun v hv w hw he => ?_⟩
    by_contra hn
    exact notMem_empty _ (hp v hv w hw he hn).2
  · rintro ⟨hl,hz,hi⟩
    exact ⟨⟨hl,hz⟩,fun v hv w hw he hn => False.elim (hn (hi hv hw he))⟩

def sameOn (S : Finset (Fin r)) (B : Fin r → Finset ℕ)
    (F : Vert r → ℕ) : Finset (Fin r) :=
  S.filter fun i => F (i,0) = F (i,1) ∧ F (i,0) ∈ B i

def mono (T : Finset (Fin r)) (F : Vert r → ℕ) : Fin r → ℕ :=
  crop T (fun i => F (i,0))

def glue (T : Finset (Fin r)) (f : Fin r → ℕ) (g : Vert r → ℕ) (v : Vert r) : ℕ :=
  if v.1 ∈ T then f v.1 else g v

lemma same_val (F : Vert r → ℕ) {v : Vert r} (hv : v.1 ∈ sameOn S B F) :
    mono (sameOn S B F) F v.1 = F v := by
  have he := (mem_filter.mp hv).2.1
  unfold mono crop
  rw [if_pos hv]
  rcases v with ⟨i,u⟩
  fin_cases u
  · rfl
  · exact he

lemma mono_reps (h : F ∈ paints S L M) (B : Fin r → Finset ℕ) :
    mono (sameOn S B F) F ∈ reps (sameOn S B F) B := by
  refine mem_reps.mpr ⟨?_,fun i hi => by simp [mono,crop,hi],?_⟩
  · intro i hi
    simpa only [mono,crop,if_pos hi] using (mem_filter.mp hi).2.2
  · intro i hi j hj he
    have h₁ : i ∈ sameOn S B F := hi
    have h₂ : j ∈ sameOn S B F := hj
    simp only [mono,crop,if_pos h₁,if_pos h₂] at he
    exact paint_index h (v := (i,0)) (w := (j,0)) (mem_both.mpr (mem_filter.mp h₁).1)
      (mem_both.mpr (mem_filter.mp h₂).1) he

lemma rest_paints (h : F ∈ paints S L (fun i => B i ∪ D i)) :
    crop (both (S \ sameOn S B F)) F ∈
      paints (S \ sameOn S B F)
        (removeInk L ((sameOn S B F).image (mono (sameOn S B F) F))) D := by
  let T := sameOn S B F
  have hs : both (S \ T) ⊆ both S := fun _ hv => mem_both.mpr (mem_sdiff.mp (mem_both.mp hv)).1
  have hl := (mem_choices.mp (mem_paints.mp h).1).1
  refine mem_paints.mpr ⟨mem_choices.mpr ⟨?_,fun v hv => by simp [crop,hv]⟩,?_⟩
  · intro v hv
    rw [crop,if_pos hv]
    refine mem_sdiff.mpr ⟨hl v (hs hv),?_⟩
    intro hn
    obtain ⟨i,hi,he⟩ := mem_image.mp hn
    have hi' := (mem_filter.mp hi).1
    rw [mono,crop,if_pos hi] at he
    have hv' := paint_index h (v := (i,0)) (mem_both.mpr hi') (hs hv) he
    exact (mem_sdiff.mp (mem_both.mp hv)).2 (hv' ▸ hi)
  · intro v hv w hw he hn
    simp only [crop,if_pos hv,if_pos hw] at he ⊢
    obtain ⟨hvw,hc⟩ := (mem_paints.mp h).2 v (hs hv) w (hs hw) he hn
    refine ⟨hvw,(mem_union.mp hc).resolve_left ?_⟩
    intro hb
    refine (mem_sdiff.mp (mem_both.mp hv)).2 (mem_filter.mpr ⟨mem_both.mp (hs hv),?_⟩)
    rcases v with ⟨i,u⟩
    rcases w with ⟨j,z⟩
    change i = j at hvw
    subst j
    fin_cases u <;> fin_cases z <;> first | exact False.elim (hn rfl) | exact ⟨he,hb⟩ |
      exact ⟨he.symm,he ▸ hb⟩

lemma glue_paint (ht : T ⊆ S) (hb : ∀ i ∈ S, ∀ u, B i ⊆ L (i,u))
    (hf : f ∈ reps T B) (hg : g ∈ paints (S \ T) (removeInk L (T.image f)) D) :
    glue T f g ∈ paints S L (fun i => B i ∪ D i) := by
  obtain ⟨hfl,_,hfi⟩ := mem_reps.mp hf
  obtain ⟨hgl,hgp⟩ := mem_paints.mp hg
  have hl := (mem_choices.mp hgl).1
  have ho {v} (h : v ∈ both S) (hn : v.1 ∉ T) : v ∈ both (S \ T) :=
    mem_both.mpr (mem_sdiff.mpr ⟨mem_both.mp h,hn⟩)
  refine mem_paints.mpr ⟨mem_choices.mpr ⟨?_,?_⟩,?_⟩
  · rintro ⟨i,u⟩ hv
    change (if i ∈ T then f i else g (i,u)) ∈ _
    by_cases h : i ∈ T
    · rw [if_pos h]
      exact hb i (ht h) u (hfl i h)
    · rw [if_neg h]
      exact (mem_sdiff.mp (hl _ (ho hv h))).1
  · intro v hv
    have hn : v.1 ∉ T := fun h => hv (mem_both.mpr (ht h))
    have hn' : v ∉ both (S \ T) := fun h => hv (mem_both.mpr (mem_sdiff.mp (mem_both.mp h)).1)
    rw [glue,if_neg hn]
    exact (mem_choices.mp hgl).2 v hn'
  · intro v hv w hw he hn
    unfold glue at he ⊢
    by_cases h : v.1 ∈ T <;> by_cases h' : w.1 ∈ T
    · rw [if_pos h,if_pos h'] at he
      rw [if_pos h]
      exact ⟨hfi h h' he,mem_union_left _ (hfl _ h)⟩
    · rw [if_pos h,if_neg h'] at he
      exact False.elim ((mem_sdiff.mp (hl _ (ho hw h'))).2 (mem_image.mpr ⟨_,h,he⟩))
    · rw [if_neg h,if_pos h'] at he
      exact False.elim ((mem_sdiff.mp (hl _ (ho hv h))).2 (mem_image.mpr ⟨_,h',he.symm⟩))
    · rw [if_neg h,if_neg h'] at he
      rw [if_neg h]
      have hp := hgp _ (ho hv h) _ (ho hw h') he hn
      exact ⟨hp.1,mem_union_right _ hp.2⟩

end PairLists

namespace PairLists
open Finset

variable {r : ℕ} {S T : Finset (Fin r)} {L : Vert r → Finset ℕ}
  {B D M : Fin r → Finset ℕ} {f : Fin r → ℕ} {F g : Vert r → ℕ}

lemma same_glue (ht : T ⊆ S) (hd : ∀ i ∈ S, Disjoint (B i) (D i))
    (hf : f ∈ reps T B) (hg : g ∈ paints (S \ T) (removeInk L (T.image f)) D) :
    sameOn S B (glue T f g) = T := by
  ext i
  rw [sameOn,mem_filter]
  constructor
  · rintro ⟨hi,he,hb⟩
    by_contra hn
    simp only [glue,if_neg hn] at he hb
    have hh := mem_sdiff.mpr ⟨hi,hn⟩
    have hm := (mem_paints.mp hg).2 (i,0) (mem_both.mpr hh)
      (i,1) (mem_both.mpr hh) he (by simp)
    exact disjoint_left.mp (hd i hi) hb hm.2
  · intro hi
    have h := (mem_reps.mp hf).1 i hi
    exact ⟨ht hi,by simp [glue,hi,h]⟩

lemma recover_glue (h : F ∈ paints S L M) (B : Fin r → Finset ℕ) :
    glue (sameOn S B F) (mono (sameOn S B F) F) (crop (both (S \ sameOn S B F)) F) = F := by
  funext v
  by_cases hv : v.1 ∈ sameOn S B F
  · rw [glue,if_pos hv]
    exact same_val F hv
  · rw [glue,if_neg hv]
    by_cases hvs : v ∈ both S
    · have h' := mem_both.mpr (mem_sdiff.mpr ⟨mem_both.mp hvs,hv⟩)
      rw [crop,if_pos h']
    · have hn : v ∉ both (S \ sameOn S B F) :=
        fun hx => hvs (mem_both.mpr (mem_sdiff.mp (mem_both.mp hx)).1)
      rw [crop,if_neg hn]
      exact ((mem_choices.mp (mem_paints.mp h).1).2 v hvs).symm

lemma recover_choices (hf : f ∈ reps T B) (hg : g ∈ paints (S \ T) (removeInk L (T.image f)) D) :
    mono T (glue T f g) = f ∧ crop (both (S \ T)) (glue T f g) = g := by
  constructor
  · funext i
    by_cases hi : i ∈ T
    · simp [mono,crop,glue,hi]
    · simp [mono,crop,hi,(mem_reps.mp hf).2.1 i hi]
  · funext v
    by_cases hv : v ∈ both (S \ T)
    · have hi := (mem_sdiff.mp (mem_both.mp hv)).2
      rw [crop,if_pos hv,glue,if_neg hi]
    · rw [crop,if_neg hv]
      exact ((mem_choices.mp (mem_paints.mp hg).1).2 v hv).symm

/-- Split by the exact set T of parts repeating a label from B. Repetitions
outside T must use D. The remaining lists exclude the labels assigned to T. -/
lemma split_paints (hb : ∀ i ∈ S, ∀ u, B i ⊆ L (i,u))
    (hd : ∀ i ∈ S, Disjoint (B i) (D i)) :
    (paints S L (fun i => B i ∪ D i)).card =
      ∑ T ∈ S.powerset, ∑ f ∈ reps T B, (paints (S \ T) (removeInk L (T.image f)) D).card := by
  classical
  simp only [← card_sigma]
  refine card_bij' (fun F _ => ⟨sameOn S B F,mono (sameOn S B F) F,
      crop (both (S \ sameOn S B F)) F⟩)
    (fun p _ => glue p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_
  · intro F hF
    exact mem_sigma.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_sigma.mpr ⟨mono_reps hF B,rest_paints hF⟩⟩
  · rintro ⟨T,f,g⟩ hp
    obtain ⟨ht,hfg⟩ := mem_sigma.mp hp
    obtain ⟨hf,hg⟩ := mem_sigma.mp hfg
    exact glue_paint (mem_powerset.mp ht) hb hf hg
  · intro F hF
    exact recover_glue hF B
  · rintro ⟨T,f,g⟩ hp
    obtain ⟨ht,hfg⟩ := mem_sigma.mp hp
    obtain ⟨hf,hg⟩ := mem_sigma.mp hfg
    have he : sameOn S B (glue T f g) = T := same_glue (mem_powerset.mp ht) hd hf hg
    have hm : mono T (glue T f g) = f ∧ crop (both (S \ T)) (glue T f g) = g :=
      recover_choices hf hg
    dsimp only
    rw [he,hm.1,hm.2]

lemma full_split (hb : ∀ i ∈ S, ∀ u, B i ⊆ L (i,u)) :
    (paints S L B).card = ∑ T ∈ S.powerset, ∑ f ∈ reps T B,
      (reps (both (S \ T)) (removeInk L (T.image f))).card := by
  simpa only [union_empty,paint_none] using
    split_paints (D := fun _ => ∅) hb (fun _ _ => disjoint_empty_right _)

lemma uniform_mass {C : Finset ℕ} (hm : ∀ i ∈ S, M i ⊆ C) :
    (paints S (fun _ => C) M).card = mass S M C.card := by
  rw [full_split (fun i hi _ => hm i hi),sum_powerset]
  unfold mass
  refine sum_congr rfl fun j _ => ?_
  rw [rook,sum_mul]
  apply sum_congr rfl
  intro T ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro f hf
  have he : T.image f ⊆ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hm i (hs hi) ((mem_reps.mp hf).1 i hi)
  unfold removeInk fill
  rw [reps_uniform,card_sdiff_of_subset he,reps_image hf,card_both,card_sdiff_of_subset hs,hc]

end PairLists

namespace PairLists
open Finset

variable {r k : ℕ} {S T : Finset (Fin r)} {L : Vert r → Finset ℕ}
  {B D M : Fin r → Finset ℕ} {f g : Fin r → ℕ}

def common (L : Vert r → Finset ℕ) (i : Fin r) : Finset ℕ := L (i,0) ∩ L (i,1)
def initial (B : Fin r → Finset ℕ) (i : Fin r) := range (B i).card
def finalSet (B : Fin r → Finset ℕ) (k : ℕ) (i : Fin r) := range k \ initial B i

lemma common_sub (L : Vert r → Finset ℕ) (i : Fin r) (u : Fin 2) :
    common L i ⊆ L (i,u) := by
  fin_cases u
  · exact inter_subset_left
  · exact inter_subset_right

lemma common_size (hl : ∀ v, (L v).card = k) (i : Fin r) : (common L i).card ≤ k :=
  (card_le_card (common_sub L i 0)).trans_eq (hl _)

lemma initial_sub (hl : ∀ v, (L v).card = k) (i : Fin r) :
    initial (common L) i ⊆ range k := range_mono (common_size hl i)

lemma small_reps (T : Finset (Fin r)) (B : Fin r → Finset ℕ) :
    (reps T (initial B)).card ≤ (reps T B).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T; simp [reps_empty]
    obtain ⟨i,hi,hm⟩ := exists_max_image T (fun j => (B j).card) h
    let V := T.erase i
    have hv : V ⊂ T := erase_ssubset hi
    have hni : i ∉ V := notMem_erase i T
    have he : T = insert i V := (insert_erase hi).symm
    have hs : ∀ j ∈ V, initial B j ⊆ initial B i :=
      fun j hj => range_mono (hm j ((erase_subset i T) hj))
    rw [he,rep_add_max hni hs,reps_last V B hni,initial,card_range]
    refine le_trans (Nat.mul_le_mul_left _ (ih _ hv)) ?_
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f hf
    have := reps_image hf
    have := card_sdiff_bound (B i) (V.image f)
    omega

lemma sum_domination {α β : Type} (A : Finset α) (B : Finset β)
    (u : α → ℕ) (v : β → ℕ) (hc : A.card ≤ B.card)
    (h : ∀ a ∈ A, ∀ b ∈ B, u a ≤ v b) :
    ∑ a ∈ A, u a ≤ ∑ b ∈ B, v b := by
  rcases A.eq_empty_or_nonempty with he|ha
  · simp [he]
  obtain ⟨x,hx,hm⟩ := exists_max_image A u ha
  calc
    _ ≤ ∑ _a ∈ A, u x := sum_le_sum hm
    _ ≤ ∑ _b ∈ B, u x := by rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc
    _ ≤ _ := sum_le_sum (h x hx)

lemma trim_palette (S : Finset (Fin r)) (C : Finset ℕ) (D : Fin r → Finset ℕ) :
    paints S (fun _ => C) D = paints S (fun _ => C) (fun i => D i ∩ C) := by
  ext F
  rw [mem_paints,mem_paints]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨h,fun v hv w hw he hn => ?_⟩
    have hi := hp v hv w hw he hn
    exact ⟨hi.1,mem_inter.mpr ⟨hi.2,(mem_choices.mp h).1 v hv⟩⟩
  · rintro ⟨h,hp⟩
    refine ⟨h,fun v hv w hw he hn => ?_⟩
    have hi := hp v hv w hw he hn
    exact ⟨hi.1,(mem_inter.mp hi.2).1⟩

lemma residual_bound (hl : ∀ v, (L v).card = k) (hs : S.card ≤ k) (ht : T ⊆ S)
    (hf : f ∈ reps T (initial (common L))) (hg : g ∈ reps T (common L)) :
    (paints (S \ T) (removeInk (fun _ => range k) (T.image f))
      (finalSet (common L) k)).card ≤
    (reps (both (S \ T)) (removeInk L (T.image g))).card := by
  let C := range k \ T.image f
  let M := fun i => finalSet (common L) k i ∩ C
  have hc : C.card = k-T.card := by
    have hi : T.image f ⊆ range k := by
      intro c h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact initial_sub hl i ((mem_reps.mp hf).1 i hi)
    unfold C
    rw [card_sdiff_of_subset hi,reps_image hf,card_range]
  have hm : ∀ i ∈ S \ T, M i ⊆ C := fun _ _ => inter_subset_right
  have hn : nested (S \ T) M := by
    intro i _ j _
    rcases le_total (common L i).card (common L j).card with h|h
    · exact Or.inr (inter_subset_inter (sdiff_subset_sdiff Subset.rfl (range_mono h)) Subset.rfl)
    · exact Or.inl (inter_subset_inter (sdiff_subset_sdiff Subset.rfl (range_mono h)) Subset.rfl)
  change (paints (S \ T) (fun _ => C) (finalSet (common L) k)).card ≤ _
  rw [trim_palette,uniform_mass hm]
  apply sdr_domination hn (by rw [hc,card_sdiff_of_subset ht]; omega) (fun i h => card_le_card (hm i h))
  · intro v _
    have := reps_image hg
    have := card_sdiff_bound (L v) (T.image g)
    have := hl v
    unfold removeInk
    omega
  · intro i _
    have hsize := card_union_add_card_inter (L (i,0)) (L (i,1))
    change (cover L i).card + (common L i).card = _ at hsize
    rw [hl,hl] at hsize
    have hb : (M i).card ≤ k-(common L i).card := by
      refine (card_le_card (show M i ⊆ finalSet (common L) k i from inter_subset_left)).trans_eq ?_
      rw [finalSet,card_sdiff_of_subset (initial_sub hl i),initial,card_range,card_range]
    have := common_size hl i
    have := reps_image hg
    have := card_sdiff_bound (cover L i) (T.image g)
    have := card_le_card ht
    rw [remove_cover]
    omega

lemma count_bound (S : Finset (Fin r)) (hl : ∀ v, (L v).card = k) (hs : S.card ≤ k) :
    (paints S (fun _ => range k) (fun _ => range k)).card ≤
      (paints S L (common L)).card := by
  have hb : ∀ i ∈ S, ∀ _u : Fin 2, initial (common L) i ⊆ range k :=
    fun i _ _ => initial_sub hl i
  have hd : ∀ i ∈ S, Disjoint (initial (common L) i) (finalSet (common L) k i) :=
    fun _ _ => disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have he : (fun i => initial (common L) i ∪ finalSet (common L) k i) =
      fun _ => range k := by
    funext i
    exact union_sdiff_of_subset (initial_sub hl i)
  rw [← he,split_paints (L := fun _ => range k) hb hd, full_split (fun i _ u => common_sub L i u)]
  apply sum_le_sum
  intro T ht
  exact sum_domination _ _ _ _ (small_reps T (common L))
    (fun _ hf _ hg => residual_bound hl hs (mem_powerset.mp ht) hf hg)

end PairLists

namespace PairLists
open Finset
open OMA.S_complete_bipair_multipartite_enumerative_choosability
open SimpleGraph

variable {r k : ℕ} {L : Vert r → Finset ℕ} {F : Vert r → ℕ}

lemma mem_full :
    F ∈ paints univ L (common L) ↔
      (∀ v, F v ∈ L v) ∧ ∀ v w, v.1 ≠ w.1 → F v ≠ F w := by
  have ha : ∀ v : Vert r, v ∈ both univ := fun _ => mem_both.mpr (mem_univ _)
  constructor
  · intro h
    exact ⟨fun v => (mem_choices.mp (mem_paints.mp h).1).1 v (ha v),
      fun v w hn he => hn (paint_index h (ha v) (ha w) he)⟩
  · rintro ⟨hl, hp⟩
    refine mem_paints.mpr ⟨mem_choices.mpr ⟨fun v _ => hl v,
      fun v h => False.elim (h (ha v))⟩, ?_⟩
    intro v _ w _ he hn
    have hij := of_not_not fun h => hp v w h he
    refine ⟨hij, ?_⟩
    rcases v with ⟨i,u⟩
    rcases w with ⟨j,z⟩
    change i = j at hij
    subst j
    have hv := hl (i,u)
    have hw : F (i,u) ∈ L (i,z) := he.symm ▸ hl (i,z)
    fin_cases u <;> fin_cases z
    · exact False.elim (hn rfl)
    · exact mem_inter.mpr ⟨hv, hw⟩
    · exact mem_inter.mpr ⟨hw, hv⟩
    · exact False.elim (hn rfl)

lemma list_count (L : Vert r → Finset ℕ) :
    numListColorings (completeEquipartiteGraph r 2) L =
      (paints univ L (common L)).card := by
  let e : ↥(paints univ L (common L)) ≃
      {c : (completeEquipartiteGraph r 2).Coloring ℕ // ∀ v, c v ∈ L v} :=
    { toFun := fun f => ⟨Coloring.mk f.val (fun h => (mem_full.mp f.property).2 _ _ h),
        (mem_full.mp f.property).1⟩
      invFun := fun c => ⟨c.val, mem_full.mpr ⟨c.property, fun _ _ h => c.val.valid h⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (RelHom.ext fun _ => rfl) }
  unfold numListColorings
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma uniform_count (r k : ℕ) :
    numListColorings (completeEquipartiteGraph r 2) (fun _ => range k) =
      chromaticCount (completeEquipartiteGraph r 2) k := by
  let e : {c : (completeEquipartiteGraph r 2).Coloring ℕ // ∀ v, c v ∈ range k} ≃
      (completeEquipartiteGraph r 2).Coloring (Fin k) :=
    { toFun := fun c => Coloring.mk (fun v => ⟨c.val v, mem_range.mp (c.property v)⟩)
        (fun h he => c.val.valid h (congrArg Fin.val he))
      invFun := fun c => ⟨Coloring.mk (fun v => (c v).val)
        (fun h he => c.valid h (Fin.ext he)), fun v => mem_range.mpr (c v).isLt⟩
      left_inv := fun _ => Subtype.ext (RelHom.ext fun _ => rfl)
      right_inv := fun _ => RelHom.ext fun _ => rfl }
  unfold numListColorings chromaticCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

lemma result (r k : ℕ) :
    listColorFunction (completeEquipartiteGraph r 2) k =
      chromaticCount (completeEquipartiteGraph r 2) k := by
  unfold listColorFunction
  have hw : chromaticCount (completeEquipartiteGraph r 2) k ∈
      {n : ℕ | ∃ L : Vert r → Finset ℕ, (∀ v, (L v).card = k) ∧
        numListColorings (completeEquipartiteGraph r 2) L = n} :=
    ⟨fun _ => range k, fun _ => card_range _, uniform_count r k⟩
  refine le_antisymm (Nat.sInf_le hw) (le_csInf ⟨_, hw⟩ ?_)
  rintro _ ⟨L, hl, rfl⟩
  by_cases hs : r ≤ k
  · have hc : common (fun _ : Vert r => range k) = fun _ => range k := by
      funext i
      exact inter_self _
    rw [← uniform_count, list_count, list_count, hc]
    exact count_bound univ hl (by simpa using hs)
  · have hz : chromaticCount (completeEquipartiteGraph r 2) k = 0 := by
      refine Fintype.card_eq_zero_iff.mpr ⟨fun c => ?_⟩
      have hi : Function.Injective (fun i : Fin r => c (i,0)) :=
        fun i j he => of_not_not fun h =>
          c.valid (show (completeEquipartiteGraph r 2).Adj (i,0) (j,0) from h) he
      exact hs (by simpa using Fintype.card_le_of_injective _ hi)
    rw [hz]
    exact Nat.zero_le _

end PairLists

theorem OMA.solution : type_of% @OMA.S_complete_bipair_multipartite_enumerative_choosability.main := by
  intro r _ k _
  exact PairLists.result r k
