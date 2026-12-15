import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H2_R1

open scoped BigOperators
namespace OMA.MO316921

theorem exists_avoiding_of_sum_card_lt
    {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (I : Finset ι) (bad : ι → Finset Ω)
    (h : (∑ i ∈ I, (bad i).card) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ bad i := by
  have hc : (I.biUnion bad).card < (Finset.univ : Finset Ω).card :=
    Finset.card_biUnion_le.trans_lt (by simpa using h)
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨ω, fun i hi hbad => hω (Finset.mem_biUnion.mpr ⟨i, hi, hbad⟩)⟩

theorem exists_avoiding_of_weight_lt
    {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (I : Finset ι) (bad : ι → Finset Ω) (weight : ι → ℕ) {d c : ℕ}
    (hc : 0 < c) (hΩ : Fintype.card Ω = d * c)
    (hbad : ∀ i ∈ I, (bad i).card ≤ weight i * c)
    (h : (∑ i ∈ I, weight i) < d) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ bad i := by
  apply exists_avoiding_of_sum_card_lt I bad
  calc
    ∑ i ∈ I, (bad i).card ≤ ∑ i ∈ I, weight i * c := Finset.sum_le_sum hbad
    _ = (∑ i ∈ I, weight i) * c := by rw [Finset.sum_mul]
    _ < Fintype.card Ω := by rw [hΩ]; exact Nat.mul_lt_mul_of_pos_right h hc

theorem card_filter_map_mem_eq_mul
    {Ω D : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq D]
    (f : Ω → D) (A : Finset D) {c : ℕ}
    (hf : ∀ d, (Finset.univ.filter (fun ω : Ω => f ω = d)).card = c) :
    (Finset.univ.filter (fun ω : Ω => f ω ∈ A)).card = A.card * c := by
  let fiber (d : D) : Finset Ω := Finset.univ.filter (fun ω => f ω = d)
  have hE : A.biUnion fiber = Finset.univ.filter (fun ω : Ω => f ω ∈ A) := by
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
    constructor
    · rintro ⟨d, hd, e⟩
      simpa only [e] using hd
    · intro h
      exact ⟨f ω, h, rfl⟩
  have hD : (↑A : Set D).PairwiseDisjoint fiber := by
    intro d _ d' _ hn
    change Disjoint (fiber d) (fiber d')
    rw [Finset.disjoint_left]
    intro ω h h'
    exact hn (((Finset.mem_filter.mp h).2).symm.trans (Finset.mem_filter.mp h').2)
  rw [← hE, Finset.card_biUnion hD]
  simp [fiber, hf, Finset.sum_const, nsmul_eq_mul]

theorem exists_avoiding_of_uniform_fibers
    {ι Ω D : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype D] [DecidableEq D]
    (I : Finset ι) (f : ι → Ω → D) (bad : ι → Finset D) {c : ℕ}
    (hc : 0 < c) (hΩ : Fintype.card Ω = Fintype.card D * c)
    (hf : ∀ i ∈ I, ∀ d, (Finset.univ.filter (fun ω : Ω => f i ω = d)).card = c)
    (h : (∑ i ∈ I, (bad i).card) < Fintype.card D) :
    ∃ ω : Ω, ∀ i ∈ I, f i ω ∉ bad i := by
  let E (i : ι) : Finset Ω := Finset.univ.filter (fun ω : Ω => f i ω ∈ bad i)
  obtain ⟨ω, hω⟩ := exists_avoiding_of_weight_lt I E (fun i => (bad i).card) hc hΩ
    (fun i hi => (card_filter_map_mem_eq_mul (f i) (bad i) (hf i hi)).le) h
  exact ⟨ω, fun i hi he => hω i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩

abbrev DistinctPair (α : Type*) := {z : α × α // z.1 ≠ z.2}

theorem exists_perm_map_pair {α : Type*} [DecidableEq α] (u v : DistinctPair α) :
    ∃ σ : Equiv.Perm α, σ u.val.1 = v.val.1 ∧ σ u.val.2 = v.val.2 := by
  let s := Equiv.swap u.val.1 v.val.1
  let t := Equiv.swap (s u.val.2) v.val.2
  have hs : s u.val.1 = v.val.1 := Equiv.swap_apply_left _ _
  have hne : v.val.1 ≠ s u.val.2 := fun e => u.property (s.injective (hs.trans e))
  refine ⟨s.trans t, ?_, ?_⟩
  · change t (s u.val.1) = v.val.1
    rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hne v.property
  · exact Equiv.swap_apply_left _ _

def permPair {α : Type*} (σ : Equiv.Perm α) (u : DistinctPair α) : DistinctPair α :=
  ⟨(σ u.val.1, σ u.val.2), fun e => u.property (σ.injective e)⟩

theorem card_perm_pair_fiber_eq {α : Type*} [Fintype α] [DecidableEq α]
    (u v u' v' : DistinctPair α) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => permPair σ u = v)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm α => permPair σ u' = v')).card := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_perm_map_pair u' u
  obtain ⟨t, ht₁, ht₂⟩ := exists_perm_map_pair v v'
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine {
    toFun := fun x => ⟨(s.trans x.val).trans t, ?_⟩
    invFun := fun x => ⟨(s.symm.trans x.val).trans t.symm, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · apply Subtype.ext
    apply Prod.ext
    · have hx := congrArg (fun q : DistinctPair α => q.val.1) x.property
      change x.val u.val.1 = v.val.1 at hx
      change t (x.val (s u'.val.1)) = v'.val.1
      rw [hs₁, hx, ht₁]
    · have hx := congrArg (fun q : DistinctPair α => q.val.2) x.property
      change x.val u.val.2 = v.val.2 at hx
      change t (x.val (s u'.val.2)) = v'.val.2
      rw [hs₂, hx, ht₂]
  · apply Subtype.ext
    apply Prod.ext
    · have hx := congrArg (fun q : DistinctPair α => q.val.1) x.property
      change x.val u'.val.1 = v'.val.1 at hx
      change t.symm (x.val (s.symm u.val.1)) = v.val.1
      rw [← hs₁, Equiv.symm_apply_apply, hx, ← ht₁, Equiv.symm_apply_apply]
    · have hx := congrArg (fun q : DistinctPair α => q.val.2) x.property
      change x.val u'.val.2 = v'.val.2 at hx
      change t.symm (x.val (s.symm u.val.2)) = v.val.2
      rw [← hs₂, Equiv.symm_apply_apply, hx, ← ht₂, Equiv.symm_apply_apply]
  · intro x
    apply Subtype.ext
    ext a
    simp
  · intro x
    apply Subtype.ext
    ext a
    simp

theorem exists_perm_avoiding_of_weight_lt
    {α : Type*} [Fintype α] [DecidableEq α]
    (I : Finset (DistinctPair α)) (bad : DistinctPair α → Finset (DistinctPair α))
    (h : (∑ u ∈ I, (bad u).card) < Fintype.card (DistinctPair α)) :
    ∃ σ : Equiv.Perm α, ∀ u ∈ I, permPair σ u ∉ bad u := by
  classical
  by_cases hD : Nonempty (DistinctPair α)
  · obtain ⟨u⟩ := hD
    let c := (Finset.univ.filter (fun σ : Equiv.Perm α => permPair σ u = u)).card
    have hc : 0 < c := Finset.card_pos.mpr
      ⟨Equiv.refl α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext rfl⟩⟩
    have hf (i j : DistinctPair α) :
        (Finset.univ.filter (fun σ : Equiv.Perm α => permPair σ i = j)).card = c :=
      card_perm_pair_fiber_eq i j u u
    have hΩ : Fintype.card (Equiv.Perm α) = Fintype.card (DistinctPair α) * c := by
      simpa using card_filter_map_mem_eq_mul (fun σ : Equiv.Perm α => permPair σ u)
        (Finset.univ : Finset (DistinctPair α)) (hf u)
    exact exists_avoiding_of_uniform_fibers I (fun i σ => permPair σ i) bad hc hΩ
      (fun i _ j => hf i j) h
  · exact ⟨Equiv.refl α, fun i _ => (hD ⟨i⟩).elim⟩

theorem card_distinctPair {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card (DistinctPair α) = Fintype.card α * (Fintype.card α - 1) := by
  have h :
      (Finset.univ.filter (fun z : α × α => z.1 ≠ z.2)) = (Finset.univ : Finset α).offDiag := by
    ext z
    simp [Finset.mem_offDiag]
  rw [Fintype.card_subtype, h, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]

theorem exists_injective_of_collision_weight_lt
    {α β : Type*} [LinearOrder α] [Fintype α] [DecidableEq β]
    (value : α → α → β)
    (h : (∑ u ∈ (Finset.univ.filter fun u : DistinctPair α => u.val.1 < u.val.2),
      (Finset.univ.filter fun v : DistinctPair α =>
        value u.val.1 v.val.1 = value u.val.2 v.val.2).card)
      < Fintype.card α * (Fintype.card α - 1)) :
    ∃ σ : Equiv.Perm α, Function.Injective (fun k => value (σ k) k) := by
  let I := Finset.univ.filter (fun u : DistinctPair α => u.val.1 < u.val.2)
  let bad (u : DistinctPair α) := Finset.univ.filter (fun v : DistinctPair α =>
    value u.val.1 v.val.1 = value u.val.2 v.val.2)
  rw [← card_distinctPair] at h
  obtain ⟨σ, hσ⟩ := exists_perm_avoiding_of_weight_lt I bad h
  refine ⟨σ.symm, ?_⟩
  intro i j hij
  by_contra hn
  have hne : σ.symm i ≠ σ.symm j := fun e => hn (σ.symm.injective e)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let u : DistinctPair α := ⟨(σ.symm i, σ.symm j), hne⟩
    apply hσ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [u, permPair] using hij
  · let u : DistinctPair α := ⟨(σ.symm j, σ.symm i), hne.symm⟩
    apply hσ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [u, permPair] using hij.symm

end OMA.MO316921

namespace SunN7.SupportGrowth
open scoped BigOperators

def pairScore {α : Type*} (g : α → α → ℤ) : List α → ℤ
  | [] => 0
  | x::xs => (xs.map (g x)).sum + pairScore g xs

theorem doubled_pairScore {α : Type*} (g : α → α → ℤ) (hs : ∀ x y, g x y = g y x)
    (xs : List α) :
    2 * pairScore g xs = (xs.offDiag.map fun p => g p.1 p.2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [((List.offDiag_cons_perm x xs).map _).sum_eq]
      simp only [pairScore,List.map_append,List.sum_append,List.map_map]
      have hmap : (xs.map (g x)).sum = (xs.map (fun t => g t x)).sum := by
        congr 1
        exact List.map_congr_left (fun _ _ => hs _ _)
      simp only [Function.comp_def]
      rw [← ih]
      change 2 * ((xs.map (g x)).sum + pairScore g xs) =
        (xs.map (g x)).sum + (xs.map (fun t => g t x)).sum + 2 * pairScore g xs
      rw [← hmap]
      ring

theorem doubled_ordered_offDiag {α : Type*} [LinearOrder α] (g : α → α → ℤ)
    (hs : ∀ x y, g x y = g y x) (S : Finset α) :
    2 * (∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), g p.1 p.2) =
      ∑ p ∈ S.offDiag, g p.1 p.2 := by
  let lo := S.offDiag.filter fun p => p.1 < p.2
  let hi := S.offDiag.filter fun p => p.2 < p.1
  have hun : lo ∪ hi = S.offDiag := by
    ext p
    simp only [lo,hi,Finset.mem_union,Finset.mem_filter,Finset.mem_offDiag]
    constructor
    · tauto
    · intro h
      exact (lt_or_gt_of_ne h.2.2).imp (fun he => ⟨h,he⟩) (fun he => ⟨h,he⟩)
  have hdis : Disjoint lo hi := by
    refine Finset.disjoint_left.mpr fun p hl hh => ?_
    exact (not_lt_of_gt ((Finset.mem_filter.mp hl).2)) ((Finset.mem_filter.mp hh).2)
  have he : (∑ p ∈ lo, g p.1 p.2) = ∑ p ∈ hi, g p.1 p.2 := by
    apply Finset.sum_bij (fun p _ => p.swap)
    · intro p hp
      unfold lo at hp; unfold hi
      simp only [Finset.mem_filter,Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at *
      exact ⟨⟨hp.1.2.1,hp.1.1,hp.1.2.2.symm⟩,hp.2⟩
    · intro a _ b _ he
      simpa using congrArg Prod.swap he
    · intro p hp
      refine ⟨p.swap,?_,by simp⟩
      unfold hi at hp; unfold lo
      simp only [Finset.mem_filter,Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at *
      exact ⟨⟨hp.1.2.1,hp.1.1,hp.1.2.2.symm⟩,hp.2⟩
    · intro p _
      exact hs _ _
  change 2 * (∑ p ∈ lo, g p.1 p.2) = ∑ p ∈ S.offDiag, g p.1 p.2
  calc
    _ = (∑ p ∈ lo, g p.1 p.2) + (∑ p ∈ hi, g p.1 p.2) := by rw [← he,two_mul]
    _ = ∑ p ∈ S.offDiag, g p.1 p.2 := by rw [← Finset.sum_union hdis,hun]

theorem pairScore_sum_offDiag {α : Type*} [LinearOrder α] (S : Finset α)
    (g : α → α → ℤ) (hg : ∀ x y, g x y = g y x) :
    (∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), g p.1 p.2) = pairScore g S.toList := by
  have h := doubled_ordered_offDiag g hg S
  have hh := doubled_pairScore g hg S.toList
  have hOff : S.offDiag.val = (S.toList.offDiag : Multiset (α × α)) := by
    unfold Finset.offDiag
    simp only
    rw [← Finset.coe_toList S]
    rfl
  have hsum : (∑ p ∈ S.offDiag, g p.1 p.2) =
      (S.toList.offDiag.map fun p => g p.1 p.2).sum := by
    change (S.offDiag.val.map _).sum = _
    rw [hOff]
    rfl
  rw [hsum, ← hh] at h
  omega

theorem pairScore_map_general {α β : Type*} (g : β → β → ℤ) (f : α → β) (xs : List α) :
    pairScore (fun x y => g (f x) (f y)) xs = pairScore g (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pairScore,List.map_cons,List.map_map,ih]; rfl

theorem pairScore_perm {F : Type*} (g : F → F → ℤ) (hs : ∀ x y, g x y = g y x)
    {xs ys : List F} (hp : xs.Perm ys) :
    pairScore g xs = pairScore g ys := by
  have h₁ := doubled_pairScore g hs xs
  have h₂ := doubled_pairScore g hs ys
  have h := (hp.offDiag.map (fun p => g p.1 p.2)).sum_eq
  omega

def deletions {α : Type*} : List α → List (List α)
  | [] => []
  | a::t => t :: (deletions t).map (a :: ·)

theorem deletions_length {α : Type*} (xs : List α) : (deletions xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [deletions,ih]

theorem deletions_mem_length {α : Type*} {xs ys : List α} (h : ys ∈ deletions xs) :
    ys.length + 1 = xs.length := by
  induction xs generalizing ys with
  | nil => simp [deletions] at h
  | cons a t ih =>
    simp only [deletions,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨z,hz,rfl⟩
    · simp
    · simp [ih hz]

theorem deletions_mem_subset {α : Type*} {xs ys : List α} (h : ys ∈ deletions xs) :
    ys ⊆ xs := by
  induction xs generalizing ys with
  | nil => simp [deletions] at h
  | cons a t ih =>
    simp only [deletions,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨z,hz,rfl⟩
    · intro x hx
      exact List.mem_cons_of_mem _ hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hz ht)

private theorem sum_map_add31 {α : Type*} (g h : α → ℤ) (xs : List α) :
    (xs.map (fun a => g a + h a)).sum = (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem sum_map_const31 {α : Type*} (z : ℤ) (xs : List α) :
    (xs.map (fun _ => z)).sum = (xs.length : ℤ) * z := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

theorem sum_map_sum_deletions {α : Type*} (f : α → ℤ) (xs : List α) :
    ((deletions xs).map (fun ys => (ys.map f).sum)).sum =
      ((xs.length : ℤ) - 1) * (xs.map f).sum := by
  induction xs with
  | nil => simp [deletions]
  | cons a t ih =>
    simp only [deletions,List.map_cons,List.sum_cons,List.map_map,Function.comp_apply,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    change (t.map f).sum + ((deletions t).map (fun z => f a + (z.map f).sum)).sum = _
    rw [sum_map_add31 (fun _ : List α => f a) (fun z : List α => (z.map f).sum) (deletions t), sum_map_const31,
      deletions_length, ih]
    ring

theorem pairScore_sum_deletions {α : Type*} (g : α → α → ℤ) (xs : List α) :
    ((deletions xs).map (pairScore g)).sum = ((xs.length : ℤ)-2) * pairScore g xs := by
  induction xs with
  | nil => simp [deletions,pairScore]
  | cons a xs ih =>
    simp only [deletions,List.map_cons,List.sum_cons,List.map_map,Function.comp_apply,
      List.length_cons,Nat.cast_add,Nat.cast_one,pairScore]
    change pairScore g xs + ((deletions xs).map (fun z => (z.map (g a)).sum + pairScore g z)).sum = _
    rw [sum_map_add31 (fun z : List α => (z.map (g a)).sum) (pairScore g) (deletions xs),sum_map_sum_deletions,ih]
    ring

theorem sum_map_le_of_mem31 {α : Type*} (f : α → ℤ) (xs : List α) (b : ℤ)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ (xs.length : ℤ) * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem deletion_perm_cons {α : Type*} {xs ds : List α} (h : ds ∈ deletions xs) :
    ∃ x ∈ xs, xs.Perm (x :: ds) := by
  induction xs generalizing ds with
  | nil => simp [deletions] at h
  | cons a xs ih =>
    simp only [deletions,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨z,hz,rfl⟩
    · exact ⟨a,List.mem_cons_self,List.Perm.refl _⟩
    · obtain ⟨x,hx,hh⟩ := ih hz
      exact ⟨x,List.mem_cons_of_mem _ hx,(hh.cons a).trans (List.Perm.swap _ _ _)⟩

end SunN7.SupportGrowth
namespace SunN7
variable {G : Type*} [Group G]

theorem generatorExponentExists [Finite G] {x g : G}
    (hx : Subgroup.zpowers x = Subgroup.zpowers g) :
    ∃ a : ℕ, a < orderOf g ∧ g ^ a = x := by
  classical
  have h : x ∈ Subgroup.zpowers g := hx ▸ Subgroup.mem_zpowers x
  simpa only [Finset.mem_image, Finset.mem_range] using
    (mem_zpowers_iff_mem_range_orderOf.mp h)

abbrev SortGraph {n : ℕ} {α : Type*} (f : Fin n → α) :=
  { p : α ×ₗ Fin n // (ofLex p).1 = f (ofLex p).2 }

def sortGraphEquiv {n : ℕ} {α : Type*} (f : Fin n → α) : Fin n ≃ SortGraph f where
  toFun i := ⟨toLex (f i, i), rfl⟩
  invFun p := (ofLex p.1).2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact congrArg toLex (Prod.ext p.property.symm rfl)

noncomputable def sortGraphIso {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Fin n ≃o SortGraph f := by
  letI := Fintype.ofEquiv _ (sortGraphEquiv f)
  exact monoEquivOfFin _ ((Fintype.card_congr (sortGraphEquiv f)).symm.trans (Fintype.card_fin n))

noncomputable def sortFin {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Equiv.Perm (Fin n) :=
  (sortGraphIso f).toEquiv.trans (sortGraphEquiv f).symm

theorem monotone_sortFin {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Monotone (f ∘ sortFin f) := by
  intro i j hij
  change f ((ofLex (sortGraphIso f i).val).2) ≤ f ((ofLex (sortGraphIso f j).val).2)
  rw [← (sortGraphIso f i).property, ← (sortGraphIso f j).property]
  exact Prod.Lex.monotone_fst_ofLex ((sortGraphIso f).monotone hij)

theorem exists_perm_of_ofFn_perm {n : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin n → α} (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i := by
  have hperm := (((sortFin f).ofFn_comp_perm f).trans h).trans
    ((sortFin g).ofFn_comp_perm g).symm
  have he := List.ofFn_injective <| hperm.eq_of_pairwise'
    (monotone_sortFin f).sortedLE_ofFn.pairwise
    (monotone_sortFin g).sortedLE_ofFn.pairwise
  refine ⟨(sortFin g).symm.trans (sortFin f), fun i => ?_⟩
  have hi := congrFun he ((sortFin g).symm i)
  simpa [Function.comp_def] using hi

end SunN7

namespace SunN8
open OMA.MO316921

def unitRatioWeight {α U : Type*} [Fintype α] [DecidableEq α] [CommGroup U] [DecidableEq U]
    (coef : α → U) (q : U) : ℕ :=
  (Finset.univ.filter (fun v : DistinctPair α => coef v.val.2 / coef v.val.1 = q)).card

end SunN8

namespace SunN7.SupportGrowth
theorem dense_deletion8 {α : Type*} (g : α → α → ℤ) (xs : List α) {m : ℕ}
    (len : xs.length = m+1) (hm : 1 ≤ m) (hm8 : m < 8)
    (dense : (((m+1).choose 2 : ℕ) : ℤ) ≤ pairScore g xs) :
    ∃ ds ∈ deletions xs, ((m.choose 2 : ℕ) : ℤ) ≤ pairScore g ds := by
  by_contra! no
  have hh := sum_map_le_of_mem31 (pairScore g) (deletions xs) ((m.choose 2 : ℕ) - (1 : ℤ))
    (fun d hd => by have := no d hd; omega)
  rw [pairScore_sum_deletions, deletions_length, len] at hh
  interval_cases m <;> norm_num [Nat.choose] at dense hh <;> omega

def ScaleCovered8 {α : Type*} [Group α] (rows : List (List α)) (xs : List α) : Prop :=
  ∃ k : α, ∃ r ∈ rows, (xs.map (k * ·)).Perm r

theorem pairScore_mulLeft_invariant {α : Type*} [Group α] (g : α → α → ℤ)
    (hinv : ∀ k x y, g (k*x) (k*y) = g x y) (k : α) (xs : List α) :
    pairScore g (xs.map (k * ·)) = pairScore g xs := by
  rw [← pairScore_map_general]
  congr 1
  funext x y
  exact hinv _ _ _

theorem dense_pruned8 {α : Type*} [Group α] (g : α → α → ℤ)
    (hs : ∀ x y, g x y = g y x)
    (hinv : ∀ k x y, g (k*x) (k*y) = g x y)
    (tab : ℕ → List (List α)) (init : [1] ∈ tab 1)
    (cutoff : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ tab n,
      pairScore g r - (r.length : ℤ) < ((n+1).choose 2 : ℕ))
    (extensions : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ tab n, ∀ j : α,
      j ∉ r → (∃ x ∈ r, g j x ≠ -1) →
      (((n+1).choose 2 : ℕ) : ℤ) ≤ pairScore g (j::r) → ScaleCovered8 (tab (n+1)) (j::r))
    {m : ℕ} (hm : 1 ≤ m) (hm8 : m ≤ 8)
    (xs : List α) (len : xs.length = m) (nd : xs.Nodup)
    (dense : ((m.choose 2 : ℕ) : ℤ) ≤ pairScore g xs) :
    ScaleCovered8 (tab m) xs := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      cases xs with
      | nil => simp at len
      | cons a tail =>
        have h0 : tail.length = 0 := by simpa using len
        rw [List.length_eq_zero_iff.mp h0]
        exact ⟨a⁻¹, [1], init, by simp⟩
    obtain ⟨ds, hd, hsD⟩ := dense_deletion8 _ _ len (by omega) (by omega) dense
    obtain ⟨x,hx,hxp⟩ := deletion_perm_cons hd
    have hnd := (hxp.nodup_iff.mp nd)
    have hlenD : ds.length = m := by have := deletions_mem_length hd; omega
    obtain ⟨k,r,hr,hrep⟩ := ih (by omega) (by omega) ds hlenD (List.nodup_cons.mp hnd).2 hsD
    let j := k*x
    have hperm : (xs.map (k * ·)).Perm (j::r) := (hxp.map (k * ·)).trans (hrep.cons _)
    have hds : pairScore g xs = pairScore g (j::r) := by
      rw [← pairScore_mulLeft_invariant g hinv k xs]
      exact pairScore_perm g hs hperm
    have hndMap : (xs.map (k * ·)).Nodup := nd.map (fun _ _ he => mul_left_cancel he)
    have hjr : j ∉ r := (List.nodup_cons.mp (hperm.nodup_iff.mp hndMap)).1
    have hn : ∃ y ∈ r, g j y ≠ -1 := by
      by_contra! hn
      have hall := sum_map_le_of_mem31 (g j) r (-1) (fun y hy => (hn y hy).le)
      have hc := cutoff m (by omega) (by omega) r hr
      rw [hds] at dense
      change ((↑((m+1).choose 2) : ℤ)) ≤ ((r.map (g j)).sum + pairScore g r) at dense
      omega
    obtain ⟨l,u,hu,hfinal⟩ := extensions m (by omega) (by omega) r hr j hjr hn (hds ▸ dense)
    refine ⟨l*k,u,hu,?_⟩
    have h := (hperm.map (l * ·)).trans hfinal
    simpa [List.map_map, Function.comp_def, mul_assoc] using h

end SunN7.SupportGrowth

namespace SunN8
open SunN7.SupportGrowth
private theorem sum_map_int_le {A : Type*} (f g : A → ℤ) (xs : List A)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem pairScore_mono_of_mem {A : Type*} (g h : A → A → ℤ) (r : List A)
    (hb : ∀ x ∈ r, ∀ y ∈ r, g x y ≤ h x y) :
    pairScore g r ≤ pairScore h r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairScore]
    exact add_le_add (sum_map_int_le _ _ _ (fun y hy => hb x (by simp) y (by simp [hy])))
      (ih (fun a ha b hb' => hb a (by simp [ha]) b (by simp [hb'])))

theorem liftedCutoff_of_pairBounds {A U : Type*} (f : A → U)
    (g : U → U → ℤ) (b : A → A → ℤ) (r : List A) (n : ℕ)
    (hb : ∀ x ∈ r, ∀ y ∈ r, g (f x) (f y) ≤ b x y)
    (hc : pairScore b r - (r.length : ℤ) < ((n+1).choose 2 : ℕ)) :
    pairScore g (r.map f) - ((r.map f).length : ℤ) < ((n+1).choose 2 : ℕ) := by
  rw [← pairScore_map_general, List.length_map]
  have h := pairScore_mono_of_mem (fun x y => g (f x) (f y)) b r hb
  omega

end SunN8

namespace SunN8
open SunN7.SupportGrowth
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentBoundLookup (k : ℕ) : ℤ :=
  (if k < 1031 then (if k < 769 then (if k < 515 then (if k < 386 then (if k < 385 then (if k < 257 then (-1) else if k = 257 then (3) else (-1)) else if k = 385 then (1) else (-1)) else if k = 386 then (1) else (if k < 513 then (-1) else if k = 513 then (1) else (-1))) else if k = 515 then (1) else (if k < 643 then (if k < 642 then (if k < 641 then (-1) else if k = 641 then (0) else (-1)) else if k = 642 then (0) else (-1)) else if k = 643 then (0) else (if k < 644 then (-1) else if k = 644 then (0) else (-1)))) else if k = 769 then (0) else (if k < 900 then (if k < 898 then (if k < 897 then (if k < 773 then (-1) else if k = 773 then (0) else (-1)) else if k = 897 then (0) else (-1)) else if k = 898 then (0) else (if k < 899 then (-1) else if k = 899 then (0) else (-1))) else if k = 900 then (0) else (if k < 1027 then (if k < 1025 then (if k < 902 then (-1) else if k = 902 then (0) else (-1)) else if k = 1025 then (0) else (-1)) else if k = 1027 then (0) else (if k < 1029 then (-1) else if k = 1029 then (0) else (-1))))) else if k = 1031 then (0) else (if k < 1793 then (if k < 1281 then (if k < 1156 then (if k < 1154 then (if k < 1153 then (-1) else if k = 1153 then (-1) else (-1)) else if k = 1154 then (-1) else (-1)) else if k = 1156 then (-1) else (if k < 1160 then (-1) else if k = 1160 then (-1) else (-1))) else if k = 1281 then (-1) else (if k < 1541 then (if k < 1537 then (if k < 1283 then (-1) else if k = 1283 then (-1) else (-1)) else if k = 1537 then (-1) else (-1)) else if k = 1541 then (-1) else (if k < 1543 then (-1) else if k = 1543 then (-1) else (-1)))) else if k = 1793 then (-1) else (if k < 2055 then (if k < 2051 then (if k < 2049 then (if k < 1795 then (-1) else if k = 1795 then (-1) else (-1)) else if k = 2049 then (0) else (-1)) else if k = 2051 then (-1) else (if k < 2053 then (-1) else if k = 2053 then (-1) else (-1))) else if k = 2055 then (0) else (if k < 4097 then (if k < 3073 then (if k < 2057 then (-1) else if k = 2057 then (-1) else (-1)) else if k = 3073 then (0) else (-1)) else if k = 4097 then (0) else (if k < 4099 then (-1) else if k = 4099 then (0) else (-1))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def posRatioKey (x y : ℕ) : ℕ :=
  ((max x y) / (Nat.gcd x y)) * 128 + ((min x y) / (Nat.gcd x y))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentPairBound (x y : ℕ) : ℤ := parentBoundLookup (posRatioKey x y)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows1 : List (List ℕ) := [[1]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows2 : List (List ℕ) := [[3,4],[2,3],[1,2],[1,3],[1,4]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows3 : List (List ℕ) := [[7,8,14],[6,7,14],[5,6,10],[4,5,8],[4,5,10],[3,4,6],[3,4,8],[3,4,12],[2,3,4],[2,3,6],[5,8,10],[3,5,6],[4,7,8],[4,7,14],[3,6,7],[2,4,5],[3,6,8],[1,2,3],[2,4,7],[1,2,4],[1,2,5],[1,2,6],[1,2,7],[1,2,8],[2,5,10],[1,3,4],[1,3,6],[2,7,14],[1,4,8]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows4 : List (List ℕ) := [[7,8,14,28],[6,7,14,28],[5,6,10,20],[4,5,8,10],[4,5,8,16],[4,5,10,20],[6,8,9,12],[3,4,6,8],[3,4,6,9],[3,4,6,12],[3,4,6,24],[3,4,8,12],[3,4,8,16],[3,4,12,24],[2,3,4,6],[2,3,4,8],[2,3,4,12],[4,6,9,12],[2,3,6,8],[2,3,6,9],[2,3,6,12],[5,8,10,20],[3,5,6,12],[7,12,14,28],[4,7,8,14],[4,7,8,16],[4,7,14,28],[7,14,16,28],[3,6,7,12],[5,10,12,20],[2,4,5,8],[2,4,5,10],[3,6,8,12],[3,6,8,16],[3,6,8,24],[1,2,3,4],[1,2,3,6],[1,2,3,8],[5,10,16,20],[3,6,10,12],[2,4,7,8],[2,4,7,14],[3,6,12,14],[1,2,4,5],[3,6,12,16],[1,2,4,6],[1,2,4,7],[1,2,4,8],[1,2,4,10],[1,2,4,12],[1,2,4,14],[1,2,4,16],[1,2,6,8],[1,2,6,12],[1,2,8,16],[2,5,10,20],[3,8,12,24],[1,3,4,6],[1,3,4,8],[1,3,6,12],[2,7,14,28],[1,4,6,8],[1,4,8,16]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows5 : List (List ℕ) := [[21,24,28,42,84],[7,8,14,28,56],[12,14,21,28,42],[10,12,15,20,30],[12,15,20,30,60],[4,5,8,10,20],[4,5,10,20,40],[6,8,9,12,18],[6,8,9,12,24],[15,20,24,30,60],[3,4,6,8,12],[3,4,6,8,16],[3,4,6,8,24],[3,4,6,9,12],[3,4,6,12,16],[3,4,6,12,18],[3,4,6,12,24],[3,4,8,12,16],[3,4,8,12,24],[3,4,8,16,32],[4,6,8,9,12],[2,3,4,5,6],[6,9,12,16,24],[2,3,4,6,7],[2,3,4,6,8],[2,3,4,6,9],[2,3,4,6,12],[2,3,4,6,16],[2,3,4,6,24],[2,3,4,8,12],[2,3,4,8,16],[4,6,9,12,18],[4,6,9,12,24],[2,3,6,8,12],[2,3,6,9,12],[2,3,6,12,18],[2,3,6,12,24],[5,8,10,20,40],[4,7,8,14,28],[12,21,28,42,84],[4,7,14,28,56],[7,14,16,28,56],[2,4,5,6,8],[2,4,5,8,10],[2,4,5,8,16],[3,6,8,9,12],[3,6,8,12,16],[3,6,8,12,18],[3,6,8,12,24],[2,4,6,7,8],[1,2,3,4,5],[1,2,3,4,6],[1,2,3,4,7],[1,2,3,4,8],[1,2,3,4,12],[1,2,3,6,8],[1,2,3,6,12],[5,10,16,20,40],[2,4,7,8,14],[2,4,7,8,16],[1,2,4,5,8],[3,6,12,16,24],[1,2,4,6,8],[1,2,4,6,12],[1,2,4,7,8],[1,2,4,8,10],[3,6,12,24,32],[1,2,4,8,12],[1,2,4,8,14],[1,2,4,8,16],[1,2,4,8,24],[1,2,4,8,32],[3,8,12,16,24],[1,3,4,6,8],[1,3,4,6,12],[1,3,6,12,24],[1,4,6,8,12],[1,4,8,16,32]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows6 : List (List ℕ) := [[21,24,28,42,56,84],[12,14,21,28,42,84],[10,12,15,20,30,60],[6,8,9,12,16,24],[6,8,9,12,18,24],[15,20,24,30,40,60],[3,4,6,8,9,12],[3,4,6,8,12,16],[3,4,6,8,12,18],[3,4,6,8,12,24],[3,4,6,8,16,24],[3,4,6,9,12,18],[3,4,6,9,12,24],[3,4,6,12,16,24],[3,4,6,12,18,24],[3,4,6,12,24,48],[3,4,8,12,16,24],[4,6,8,9,12,24],[2,3,4,5,6,8],[6,9,12,16,18,24],[2,3,4,6,7,8],[2,3,4,6,8,12],[2,3,4,6,8,16],[2,3,4,6,8,24],[2,3,4,6,9,12],[2,3,4,6,12,16],[2,3,4,6,12,18],[2,3,4,6,12,24],[2,3,4,8,12,16],[2,3,4,8,12,24],[4,6,9,12,18,24],[2,3,6,8,12,16],[2,3,6,8,12,24],[2,3,6,9,12,18],[3,6,8,9,12,18],[3,6,8,9,12,24],[3,6,8,12,16,24],[3,6,8,12,18,24],[3,6,8,12,24,48],[1,2,3,4,5,6],[1,2,3,4,6,7],[1,2,3,4,6,8],[1,2,3,4,6,12],[1,2,3,4,8,12],[1,2,3,4,8,16],[1,2,3,6,8,12],[3,6,12,16,24,48],[1,2,4,6,8,12],[1,2,4,6,8,16],[1,2,4,8,12,16],[1,2,4,8,16,32],[1,3,4,6,8,12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows7 : List (List ℕ) := [[6,8,9,12,18,24,36],[3,4,6,8,9,12,24],[3,4,6,8,12,16,24],[3,4,6,8,12,16,32],[3,4,6,8,12,18,24],[3,4,6,8,12,24,48],[3,4,6,9,12,18,24],[2,3,4,6,8,9,12],[2,3,4,6,8,12,16],[2,3,4,6,8,12,24],[3,6,8,9,12,18,24],[3,6,8,12,16,24,32],[3,6,8,12,16,24,48],[1,2,3,4,6,8,12],[1,2,3,4,6,8,16],[1,2,3,4,6,12,24],[1,2,4,6,8,12,16],[1,2,4,6,8,12,24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows8 : List (List ℕ) := [[3,4,6,8,12,16,24,32],[3,4,6,8,12,16,24,48],[2,3,4,6,8,12,16,24],[1,2,3,4,6,8,12,16],[1,2,3,4,6,8,12,24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericNatRows : ℕ → List (List ℕ)
  | 1 => genericNatRows1
  | 2 => genericNatRows2
  | 3 => genericNatRows3
  | 4 => genericNatRows4
  | 5 => genericNatRows5
  | 6 => genericNatRows6
  | 7 => genericNatRows7
  | 8 => genericNatRows8
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_1 : (genericNatRows1.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((1+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_2 : (genericNatRows2.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((2+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_3 : (genericNatRows3.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((3+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_4 : (genericNatRows4.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((4+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_5 : (genericNatRows5.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((5+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_6 : (genericNatRows6.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((6+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_7 : (genericNatRows7.all fun r =>
    decide (pairScore parentPairBound r - (r.length : ℤ) < ((7+1).choose 2 : ℕ))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutoff_parent_all : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n,
    pairScore parentPairBound r - (r.length : ℤ) < ((n+1).choose 2 : ℕ) := by
  intro n hn0 hn8 r hr
  interval_cases n <;> first
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_1) r hr)
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_2) r hr)
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_3) r hr)
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_4) r hr)
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_5) r hr)
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_6) r hr)
  | exact of_decide_eq_true ((List.all_eq_true.mp cutoff_parent_7) r hr)
end SunN8

namespace SunN8
open SunN7.SupportGrowth
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericBoundLookup (k : ℕ) : ℤ :=
  (if k < 6145 then (if k < 3206 then (if k < 1797 then (if k < 1027 then (if k < 769 then (if k < 515 then (if k < 386 then (if k < 385 then (if k < 257 then (-1) else if k = 257 then (3) else (-1)) else if k = 385 then (1) else (-1)) else if k = 386 then (1) else (if k < 513 then (-1) else if k = 513 then (1) else (-1))) else if k = 515 then (1) else (if k < 643 then (if k < 642 then (if k < 641 then (-1) else if k = 641 then (0) else (-1)) else if k = 642 then (0) else (-1)) else if k = 643 then (0) else (if k < 644 then (-1) else if k = 644 then (0) else (-1)))) else if k = 769 then (0) else (if k < 900 then (if k < 898 then (if k < 897 then (if k < 773 then (-1) else if k = 773 then (0) else (-1)) else if k = 897 then (0) else (-1)) else if k = 898 then (0) else (if k < 899 then (-1) else if k = 899 then (0) else (-1))) else if k = 900 then (0) else (if k < 902 then (if k < 901 then (-1) else if k = 901 then (0) else (-1)) else if k = 902 then (0) else (if k < 1025 then (-1) else if k = 1025 then (0) else (-1))))) else if k = 1027 then (0) else (if k < 1281 then (if k < 1156 then (if k < 1153 then (if k < 1031 then (if k < 1029 then (-1) else if k = 1029 then (0) else (-1)) else if k = 1031 then (0) else (-1)) else if k = 1153 then (-1) else (if k < 1154 then (-1) else if k = 1154 then (-1) else (-1))) else if k = 1156 then (-1) else (if k < 1159 then (if k < 1157 then (-1) else if k = 1157 then (-1) else (-1)) else if k = 1159 then (-1) else (if k < 1160 then (-1) else if k = 1160 then (-1) else (-1)))) else if k = 1281 then (-1) else (if k < 1541 then (if k < 1289 then (if k < 1287 then (if k < 1283 then (-1) else if k = 1283 then (-1) else (-1)) else if k = 1287 then (-1) else (-1)) else if k = 1289 then (-1) else (if k < 1537 then (-1) else if k = 1537 then (-1) else (-1))) else if k = 1541 then (-1) else (if k < 1793 then (if k < 1543 then (-1) else if k = 1543 then (-1) else (-1)) else if k = 1793 then (-1) else (if k < 1795 then (-1) else if k = 1795 then (-1) else (-1)))))) else if k = 1797 then (-1) else (if k < 2563 then (if k < 2051 then (if k < 1927 then (if k < 1922 then (if k < 1921 then (if k < 1801 then (-1) else if k = 1801 then (-1) else (-1)) else if k = 1921 then (-1) else (-1)) else if k = 1922 then (-1) else (if k < 1924 then (-1) else if k = 1924 then (-1) else (-1))) else if k = 1927 then (-1) else (if k < 1934 then (if k < 1928 then (-1) else if k = 1928 then (-1) else (-1)) else if k = 1934 then (-1) else (if k < 2049 then (-1) else if k = 2049 then (-1) else (-1)))) else if k = 2051 then (-1) else (if k < 2305 then (if k < 2057 then (if k < 2055 then (if k < 2053 then (-1) else if k = 2053 then (-1) else (-1)) else if k = 2055 then (-1) else (-1)) else if k = 2057 then (-1) else (if k < 2063 then (-1) else if k = 2063 then (-1) else (-1))) else if k = 2305 then (-1) else (if k < 2311 then (if k < 2309 then (-1) else if k = 2309 then (-1) else (-1)) else if k = 2311 then (-1) else (if k < 2561 then (-1) else if k = 2561 then (-1) else (-1))))) else if k = 2563 then (-1) else (if k < 2704 then (if k < 2692 then (if k < 2689 then (if k < 2569 then (if k < 2567 then (-1) else if k = 2567 then (-1) else (-1)) else if k = 2569 then (-1) else (-1)) else if k = 2689 then (-1) else (if k < 2690 then (-1) else if k = 2690 then (-1) else (-1))) else if k = 2692 then (-1) else (if k < 2696 then (if k < 2693 then (-1) else if k = 2693 then (-1) else (-1)) else if k = 2696 then (-1) else (if k < 2698 then (-1) else if k = 2698 then (-1) else (-1)))) else if k = 2704 then (-1) else (if k < 3201 then (if k < 3077 then (if k < 3073 then (if k < 2708 then (-1) else if k = 2708 then (-1) else (-1)) else if k = 3073 then (-1) else (-1)) else if k = 3077 then (-1) else (if k < 3079 then (-1) else if k = 3079 then (-1) else (-1))) else if k = 3201 then (0) else (if k < 3203 then (if k < 3202 then (-1) else if k = 3202 then (0) else (-1)) else if k = 3203 then (0) else (if k < 3204 then (-1) else if k = 3204 then (-1) else (-1))))))) else if k = 3206 then (0) else (if k < 4123 then (if k < 3476 then (if k < 3457 then (if k < 3214 then (if k < 3209 then (if k < 3208 then (if k < 3207 then (-1) else if k = 3207 then (-1) else (-1)) else if k = 3208 then (-1) else (-1)) else if k = 3209 then (-1) else (if k < 3212 then (-1) else if k = 3212 then (-1) else (-1))) else if k = 3214 then (-1) else (if k < 3221 then (if k < 3218 then (if k < 3216 then (-1) else if k = 3216 then (-1) else (-1)) else if k = 3218 then (-1) else (-1)) else if k = 3221 then (-1) else (if k < 3224 then (-1) else if k = 3224 then (-1) else (-1)))) else if k = 3457 then (-1) else (if k < 3464 then (if k < 3461 then (if k < 3460 then (if k < 3458 then (-1) else if k = 3458 then (-1) else (-1)) else if k = 3460 then (0) else (-1)) else if k = 3461 then (0) else (if k < 3463 then (-1) else if k = 3463 then (-1) else (-1))) else if k = 3464 then (-1) else (if k < 3470 then (if k < 3466 then (-1) else if k = 3466 then (0) else (-1)) else if k = 3470 then (-1) else (if k < 3472 then (-1) else if k = 3472 then (-1) else (-1))))) else if k = 3476 then (0) else (if k < 3847 then (if k < 3599 then (if k < 3589 then (if k < 3587 then (if k < 3585 then (-1) else if k = 3585 then (-1) else (-1)) else if k = 3587 then (-1) else (-1)) else if k = 3589 then (-1) else (if k < 3593 then (-1) else if k = 3593 then (0) else (-1))) else if k = 3599 then (-1) else (if k < 3611 then (if k < 3609 then (-1) else if k = 3609 then (-1) else (-1)) else if k = 3611 then (0) else (if k < 3841 then (-1) else if k = 3841 then (-1) else (-1)))) else if k = 3847 then (-1) else (if k < 4105 then (if k < 4101 then (if k < 4099 then (if k < 4097 then (-1) else if k = 4097 then (-1) else (-1)) else if k = 4099 then (-1) else (-1)) else if k = 4101 then (-1) else (if k < 4103 then (-1) else if k = 4103 then (-1) else (-1))) else if k = 4105 then (-1) else (if k < 4117 then (if k < 4111 then (-1) else if k = 4111 then (-1) else (-1)) else if k = 4117 then (-1) else (if k < 4121 then (-1) else if k = 4121 then (-1) else (-1)))))) else if k = 4123 then (-1) else (if k < 5121 then (if k < 4496 then (if k < 4486 then (if k < 4483 then (if k < 4482 then (if k < 4481 then (-1) else if k = 4481 then (0) else (-1)) else if k = 4482 then (0) else (-1)) else if k = 4483 then (0) else (if k < 4484 then (-1) else if k = 4484 then (-1) else (-1))) else if k = 4486 then (0) else (if k < 4489 then (if k < 4488 then (-1) else if k = 4488 then (-1) else (-1)) else if k = 4489 then (-1) else (if k < 4492 then (-1) else if k = 4492 then (-1) else (-1)))) else if k = 4496 then (-1) else (if k < 4613 then (if k < 4512 then (if k < 4504 then (if k < 4498 then (-1) else if k = 4498 then (-1) else (-1)) else if k = 4504 then (-1) else (-1)) else if k = 4512 then (-1) else (if k < 4609 then (-1) else if k = 4609 then (-1) else (-1))) else if k = 4613 then (-1) else (if k < 4633 then (if k < 4615 then (-1) else if k = 4615 then (-1) else (-1)) else if k = 4633 then (-1) else (if k < 4643 then (-1) else if k = 4643 then (-1) else (-1))))) else if k = 5121 then (0) else (if k < 5761 then (if k < 5147 then (if k < 5129 then (if k < 5127 then (if k < 5123 then (-1) else if k = 5123 then (0) else (-1)) else if k = 5127 then (0) else (-1)) else if k = 5129 then (-1) else (if k < 5141 then (-1) else if k = 5141 then (0) else (-1))) else if k = 5147 then (-1) else (if k < 5381 then (if k < 5377 then (-1) else if k = 5377 then (0) else (-1)) else if k = 5381 then (0) else (if k < 5401 then (-1) else if k = 5401 then (0) else (-1)))) else if k = 5761 then (-1) else (if k < 5774 then (if k < 5767 then (if k < 5764 then (if k < 5762 then (-1) else if k = 5762 then (0) else (-1)) else if k = 5764 then (0) else (-1)) else if k = 5767 then (0) else (if k < 5768 then (-1) else if k = 5768 then (0) else (-1))) else if k = 5774 then (0) else (if k < 5788 then (if k < 5776 then (-1) else if k = 5776 then (0) else (-1)) else if k = 5788 then (0) else (if k < 5792 then (-1) else if k = 5792 then (-1) else (-1)))))))) else if k = 6145 then (0) else (if k < 9241 then (if k < 7183 then (if k < 6296 then (if k < 6278 then (if k < 6273 then (if k < 6169 then (if k < 6151 then (if k < 6149 then (-1) else if k = 6149 then (-1) else (-1)) else if k = 6151 then (0) else (-1)) else if k = 6169 then (-1) else (if k < 6179 then (-1) else if k = 6179 then (-1) else (-1))) else if k = 6273 then (0) else (if k < 6276 then (if k < 6275 then (if k < 6274 then (-1) else if k = 6274 then (0) else (-1)) else if k = 6275 then (0) else (-1)) else if k = 6276 then (0) else (if k < 6277 then (-1) else if k = 6277 then (0) else (-1)))) else if k = 6278 then (0) else (if k < 6287 then (if k < 6282 then (if k < 6281 then (if k < 6280 then (-1) else if k = 6280 then (0) else (-1)) else if k = 6281 then (1) else (-1)) else if k = 6282 then (0) else (if k < 6284 then (-1) else if k = 6284 then (0) else (-1))) else if k = 6287 then (0) else (if k < 6290 then (if k < 6288 then (-1) else if k = 6288 then (-1) else (-1)) else if k = 6290 then (0) else (if k < 6292 then (-1) else if k = 6292 then (0) else (-1))))) else if k = 6296 then (0) else (if k < 6409 then (if k < 6320 then (if k < 6308 then (if k < 6304 then (if k < 6302 then (-1) else if k = 6302 then (-1) else (-1)) else if k = 6304 then (-1) else (-1)) else if k = 6308 then (-1) else (if k < 6312 then (-1) else if k = 6312 then (-1) else (-1))) else if k = 6320 then (-1) else (if k < 6403 then (if k < 6401 then (-1) else if k = 6401 then (0) else (-1)) else if k = 6403 then (0) else (if k < 6407 then (-1) else if k = 6407 then (-1) else (-1)))) else if k = 6409 then (0) else (if k < 7169 then (if k < 6917 then (if k < 6913 then (if k < 6421 then (-1) else if k = 6421 then (-1) else (-1)) else if k = 6913 then (0) else (-1)) else if k = 6917 then (0) else (if k < 6919 then (-1) else if k = 6919 then (0) else (-1))) else if k = 7169 then (0) else (if k < 7173 then (if k < 7171 then (-1) else if k = 7171 then (0) else (-1)) else if k = 7173 then (0) else (if k < 7177 then (-1) else if k = 7177 then (0) else (-1)))))) else if k = 7183 then (0) else (if k < 8195 then (if k < 8068 then (if k < 7687 then (if k < 7213 then (if k < 7195 then (if k < 7193 then (-1) else if k = 7193 then (0) else (-1)) else if k = 7195 then (0) else (-1)) else if k = 7213 then (0) else (if k < 7681 then (-1) else if k = 7681 then (0) else (-1))) else if k = 7687 then (0) else (if k < 8065 then (if k < 7729 then (-1) else if k = 7729 then (-1) else (-1)) else if k = 8065 then (0) else (if k < 8066 then (-1) else if k = 8066 then (0) else (-1)))) else if k = 8068 then (0) else (if k < 8084 then (if k < 8074 then (if k < 8072 then (if k < 8069 then (-1) else if k = 8069 then (1) else (-1)) else if k = 8072 then (0) else (-1)) else if k = 8074 then (1) else (if k < 8080 then (-1) else if k = 8080 then (0) else (-1))) else if k = 8084 then (1) else (if k < 8104 then (if k < 8096 then (-1) else if k = 8096 then (0) else (-1)) else if k = 8104 then (0) else (if k < 8193 then (-1) else if k = 8193 then (0) else (-1))))) else if k = 8195 then (0) else (if k < 8237 then (if k < 8213 then (if k < 8201 then (if k < 8199 then (if k < 8197 then (-1) else if k = 8197 then (0) else (-1)) else if k = 8199 then (0) else (-1)) else if k = 8201 then (0) else (if k < 8207 then (-1) else if k = 8207 then (0) else (-1))) else if k = 8213 then (0) else (if k < 8219 then (if k < 8217 then (-1) else if k = 8217 then (0) else (-1)) else if k = 8219 then (0) else (if k < 8227 then (-1) else if k = 8227 then (0) else (-1)))) else if k = 8237 then (0) else (if k < 8969 then (if k < 8961 then (if k < 8255 then (if k < 8241 then (-1) else if k = 8241 then (0) else (-1)) else if k = 8255 then (0) else (-1)) else if k = 8961 then (0) else (if k < 8963 then (-1) else if k = 8963 then (0) else (-1))) else if k = 8969 then (0) else (if k < 9221 then (if k < 9217 then (-1) else if k = 9217 then (-1) else (-1)) else if k = 9221 then (0) else (if k < 9223 then (-1) else if k = 9223 then (0) else (-1))))))) else if k = 9241 then (0) else (if k < 16389 then (if k < 12337 then (if k < 10303 then (if k < 10247 then (if k < 10241 then (if k < 9265 then (if k < 9251 then (-1) else if k = 9251 then (-1) else (-1)) else if k = 9265 then (0) else (-1)) else if k = 10241 then (1) else (if k < 10243 then (-1) else if k = 10243 then (0) else (-1))) else if k = 10247 then (1) else (if k < 10267 then (if k < 10261 then (if k < 10249 then (-1) else if k = 10249 then (0) else (-1)) else if k = 10261 then (1) else (-1)) else if k = 10267 then (0) else (if k < 10289 then (-1) else if k = 10289 then (0) else (-1)))) else if k = 10303 then (0) else (if k < 12293 then (if k < 10777 then (if k < 10757 then (if k < 10753 then (-1) else if k = 10753 then (0) else (-1)) else if k = 10757 then (0) else (-1)) else if k = 10777 then (-1) else (if k < 12289 then (-1) else if k = 12289 then (0) else (-1))) else if k = 12293 then (0) else (if k < 12313 then (if k < 12295 then (-1) else if k = 12295 then (1) else (-1)) else if k = 12313 then (0) else (if k < 12323 then (-1) else if k = 12323 then (-1) else (-1))))) else if k = 12337 then (0) else (if k < 14345 then (if k < 12559 then (if k < 12549 then (if k < 12547 then (if k < 12545 then (-1) else if k = 12545 then (1) else (-1)) else if k = 12547 then (0) else (-1)) else if k = 12549 then (1) else (if k < 12553 then (-1) else if k = 12553 then (1) else (-1))) else if k = 12559 then (1) else (if k < 14339 then (if k < 14337 then (-1) else if k = 14337 then (0) else (-1)) else if k = 14339 then (0) else (if k < 14341 then (-1) else if k = 14341 then (0) else (-1)))) else if k = 14345 then (0) else (if k < 15361 then (if k < 14363 then (if k < 14361 then (if k < 14351 then (-1) else if k = 14351 then (1) else (-1)) else if k = 14361 then (0) else (-1)) else if k = 14363 then (0) else (if k < 14381 then (-1) else if k = 14381 then (1) else (-1))) else if k = 15361 then (0) else (if k < 16385 then (if k < 15367 then (-1) else if k = 15367 then (1) else (-1)) else if k = 16385 then (0) else (if k < 16387 then (-1) else if k = 16387 then (0) else (-1)))))) else if k = 16389 then (1) else (if k < 20501 then (if k < 16433 then (if k < 16409 then (if k < 16399 then (if k < 16393 then (if k < 16391 then (-1) else if k = 16391 then (1) else (-1)) else if k = 16393 then (0) else (-1)) else if k = 16399 then (0) else (if k < 16405 then (-1) else if k = 16405 then (0) else (-1))) else if k = 16409 then (1) else (if k < 16419 then (if k < 16411 then (-1) else if k = 16411 then (0) else (-1)) else if k = 16419 then (1) else (if k < 16429 then (-1) else if k = 16429 then (1) else (-1)))) else if k = 16433 then (0) else (if k < 20481 then (if k < 18437 then (if k < 18433 then (if k < 16447 then (-1) else if k = 16447 then (1) else (-1)) else if k = 18433 then (0) else (-1)) else if k = 18437 then (0) else (if k < 18439 then (-1) else if k = 18439 then (0) else (-1))) else if k = 20481 then (3) else (if k < 20487 then (if k < 20483 then (-1) else if k = 20483 then (0) else (-1)) else if k = 20487 then (1) else (if k < 20489 then (-1) else if k = 20489 then (0) else (-1))))) else if k = 20501 then (3) else (if k < 28681 then (if k < 24583 then (if k < 24577 then (if k < 21509 then (if k < 21505 then (-1) else if k = 21505 then (1) else (-1)) else if k = 21509 then (1) else (-1)) else if k = 24577 then (1) else (if k < 24581 then (-1) else if k = 24581 then (0) else (-1))) else if k = 24583 then (3) else (if k < 28675 then (if k < 28673 then (-1) else if k = 28673 then (1) else (-1)) else if k = 28675 then (1) else (if k < 28677 then (-1) else if k = 28677 then (1) else (-1)))) else if k = 28681 then (1) else (if k < 32775 then (if k < 32771 then (if k < 32769 then (if k < 28687 then (-1) else if k = 28687 then (1) else (-1)) else if k = 32769 then (1) else (-1)) else if k = 32771 then (0) else (if k < 32773 then (-1) else if k = 32773 then (3) else (-1))) else if k = 32775 then (1) else (if k < 32783 then (if k < 32777 then (-1) else if k = 32777 then (0) else (-1)) else if k = 32783 then (1) else (if k < 32789 then (-1) else if k = 32789 then (1) else (-1)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericPairBound (x y : ℕ) : ℤ := genericBoundLookup (posRatioKey x y)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coefficientRatios8 : List (ℕ × ℕ) :=
  [(1,8),(1,7),(1,6),(1,5),(1,4),(2,7),(1,3),(3,8),(2,5),(3,7),(1,2),(4,7),(3,5),(5,8),(2,3),(5,7),(3,4),(4,5),(5,6),(6,7),(7,8),(8,7),(7,6),(6,5),(5,4),(4,3),(7,5),(3,2),(8,5),(5,3),(7,4),(2,1),(7,3),(5,2),(8,3),(3,1),(7,2),(4,1),(5,1),(6,1),(7,1),(8,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def buildRawGrowth (r : List ℕ) (x : ℕ) (q : ℕ × ℕ) : List ℕ :=
  x*q.1 :: r.map (·*q.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primitiveGrowth (z : List ℕ) : List ℕ :=
  let g := z.foldl Nat.gcd 0
  (z.map (· / g)).insertionSort (· ≤ ·)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericGrowthCandidate (n : ℕ) (next : List (List ℕ)) (z : List ℕ) : Bool :=
  if z.tail.contains (z.headD 0) then true else
  decide (pairScore genericPairBound z < ((n+1).choose 2 : ℕ)) ||
    next.contains (primitiveGrowth z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def genericGrowthParent (n : ℕ) (next : List (List ℕ)) (r : List ℕ) : Bool :=
  r.all fun x => coefficientRatios8.all fun q => genericGrowthCandidate n next (buildRawGrowth r x q)
end SunN8

namespace SunN8

def fiveRows : List (List ℕ × List ℕ) :=
  [([3,4,6,8,12,16,24,32],[1,2,3,4,5,8,7,6]),
   ([3,4,6,8,12,16,24,48],[1,2,3,4,5,6,7,8]),
   ([2,3,4,6,8,12,16,24],[1,2,3,4,5,6,7,8]),
   ([1,2,3,4,6,8,12,16],[1,2,3,4,5,6,7,8]),
   ([1,2,3,4,6,8,12,24],[1,2,3,4,5,6,7,8])]

def assigned8 (r : List ℕ × List ℕ) := r.1.zipWith (· * ·) r.2

theorem five_shape_numeric : ∀ r ∈ fiveRows, r.1.length = 8 ∧
    r.2.Perm [1,2,3,4,5,6,7,8] ∧ (assigned8 r).Nodup ∧ ∀ n ∈ assigned8 r, n ≤ 384 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem five_shape_small_numeric : ∀ i : Fin 385, 121 ≤ i.val → i.val.Coprime 210 →
    ¬ i.val.Prime → ∀ r ∈ fiveRows, ((assigned8 r).map fun n => n % i.val).Nodup := by
  decide +kernel

theorem nodup_mod_cast {m : ℕ} [NeZero m] (r : List ℕ)
    (h : (r.map fun n => n % m).Nodup) :
    (r.map fun (n : ℕ) => (n : ZMod m)).Nodup := by
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons,List.nodup_cons] at h ⊢
    refine ⟨?_,ih h.2⟩
    intro hh
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hh
    apply h.1
    refine List.mem_map.mpr ⟨b,hb,?_⟩
    simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

theorem five_shape_witness {m : ℕ} [NeZero m] (hm : 121 ≤ m)
    (hc : m.Coprime 210) (hprime : ¬ m.Prime) (r : List ℕ × List ℕ) (hr : r ∈ fiveRows) :
    ((assigned8 r).map (fun (n : ℕ) => (n : ZMod m))).Nodup := by
  apply nodup_mod_cast
  by_cases hn : m < 385
  · exact five_shape_small_numeric ⟨m,hn⟩ hm hc hprime r hr
  obtain ⟨_,_,hd,hb⟩ := five_shape_numeric r hr
  have eqm : ((assigned8 r).map fun n => n % m) = assigned8 r := by
    conv_rhs => rw [← List.map_id (assigned8 r)]
    apply List.map_congr_left
    intro n h
    exact Nat.mod_eq_of_lt ((hb n h).trans_lt (by omega))
  rwa [eqm]

end SunN8

open Function
open SunN7.SupportGrowth
namespace SunN8
theorem lift_denseTable_perm8 {F : Type*} [Group F] [LinearOrder F]
    (a c : Fin 8 → F) (rows : List (List F))
    (h : ScaleCovered8 rows (List.ofFn a))
    (sol : ∀ r ∈ rows, ∀ b : Fin 8 → F, List.ofFn b = r →
      ∃ τ : Equiv.Perm (Fin 8), Injective (fun i => b i * c (τ i))) :
    ∃ π : Equiv.Perm (Fin 8), Injective (fun i => a (π i) * c i) := by
  obtain ⟨k,r,hr,hp⟩ := h
  have hlen : r.length = 8 := by
    have := hp.length_eq
    simpa using this.symm
  let b : Fin 8 → F := fun i => r[i.val]'(by rw [hlen]; exact i.isLt)
  have hbr : List.ofFn b = r := by
    apply List.ext_getElem
    · simpa using hlen.symm
    · intros
      rw [List.getElem_ofFn]
  have hp' : (List.ofFn fun i => k * a i).Perm (List.ofFn b) := by
    change (List.ofFn ((k * ·) ∘ a)).Perm (List.ofFn b)
    rwa [hbr, ← List.map_ofFn]
  obtain ⟨σ,hσ⟩ := SunN7.exists_perm_of_ofFn_perm hp'
  obtain ⟨τ,hτ⟩ := sol r hr b hbr
  refine ⟨τ.symm.trans σ, fun i j hij => ?_⟩
  have hh := congrArg (k * ·) hij
  change k * (a (σ (τ.symm i)) * c i) = k * (a (σ (τ.symm j)) * c j) at hh
  rw [← mul_assoc, ← mul_assoc, hσ, hσ] at hh
  have h' : τ.symm i = τ.symm j := hτ (by simpa using hh)
  exact τ.symm.injective h'
end SunN8

open Function
namespace SunN8
theorem fiveRows_perm_adapter {m : ℕ} [NeZero m]
    (hm : 121 ≤ m) (hc : m.Coprime 210) (hp : ¬m.Prime)
    (r : List ℕ × List ℕ) (hr : r ∈ fiveRows)
    (b c : Fin 8 → (ZMod m)ˣ)
    (hb : List.ofFn (fun i => (b i : ZMod m)) = r.1.map (fun n : ℕ => (n : ZMod m)))
    (hcoef : ∀ i, (c i : ZMod m) = (i.val + 1 : ℕ)) :
    ∃ τ : Equiv.Perm (Fin 8), Function.Injective (fun i => b i * c (τ i)) := by
  obtain ⟨h₁,h₂,-⟩ := five_shape_numeric r hr
  have hlen₂ : r.2.length = 8 := by simpa using h₂.length_eq
  let d : Fin 8 → ℕ := fun i => r.2[i.val]'(by rw [hlen₂]; exact i.isLt)
  let v : Fin 8 → ℕ := fun i => i.val + 1
  have hd : List.ofFn d = r.2 := by
    apply List.ext_getElem
    · simpa using hlen₂.symm
    · intros
      rw [List.getElem_ofFn]
  have hv : List.ofFn v = [1,2,3,4,5,6,7,8] := by decide
  obtain ⟨τ,hτ⟩ := SunN7.exists_perm_of_ofFn_perm (f := v) (g := d) (by rwa [hv,hd, List.perm_comm])
  refine ⟨τ,?_⟩
  have hnd := five_shape_witness hm hc hp r hr
  have hh : List.ofFn (fun i => ((b i : ZMod m) * (c (τ i) : ZMod m))) =
      (assigned8 r).map (fun n : ℕ => (n : ZMod m)) := by
    apply List.ext_getElem
    · simp [assigned8,List.length_zipWith,h₁,hlen₂]
    · intro i hi hj
      have hi8 : i < 8 := by simpa only [List.length_ofFn] using hi
      have hbi : (List.ofFn (fun i => (b i : ZMod m)))[i]'(by simpa only [List.length_ofFn] using hi8) =
          (r.1.map (fun n : ℕ => (n : ZMod m)))[i]'(by simp [h₁, hi8]) := by
        congr 1
      simp only [List.getElem_ofFn,List.getElem_map,assigned8,List.getElem_zipWith,Nat.cast_mul]
      have e₂ := hτ ⟨i,hi8⟩
      change (τ ⟨i,hi8⟩).val + 1 = r.2[i] at e₂
      have e₁ : (b ⟨i,hi8⟩ : ZMod m) = (r.1[i] : ℕ) := by
        rw [List.getElem_ofFn,List.getElem_map] at hbi
        exact hbi
      simp only [hcoef, e₁, e₂]
  intro i j hij
  apply List.nodup_ofFn.mp (hh.symm ▸ hnd)
  exact congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) hij
end SunN8

namespace SunN8
open SunN7

theorem generatorExponentCoprime {G : Type*} [Group G] [Finite G] {g : G} {e : ℕ}
    (hg : Subgroup.zpowers (g ^ e) = Subgroup.zpowers g) : e.Coprime (orderOf g) := by
  have hEq : orderOf (g ^ e) = orderOf g := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, hg]
  change Nat.gcd e (orderOf g) = 1
  rw [Nat.gcd_comm]
  have hpos := orderOf_pos g
  have hposGcd := Nat.gcd_pos_of_pos_left e hpos
  by_contra h
  have hlarge : 1 < Nat.gcd (orderOf g) e := by omega
  have hlt := Nat.div_lt_self hpos hlarge
  rw [orderOf_pow] at hEq
  omega

theorem prime_dvd_order_ge_eleven {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Finset.Icc 2 9)
    (g : G) {p : ℕ} (hp : p.Prime) (hpd : p ∣ orderOf g) : 11 ≤ p := by
  by_contra hn
  have h10 : p ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ hp)
  have hp9 : p ≤ 9 := by omega
  apply hsmall (g ^ (orderOf g / p))
  rw [orderOf_pow_orderOf_div (orderOf_pos g).ne' hpd]
  exact Finset.mem_Icc.mpr ⟨hp.two_le,hp9⟩

theorem small_coeff_coprime_order {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Finset.Icc 2 9)
    (g : G) {k : ℕ} (hk : 0 < k) (hk8 : k ≤ 8) : k.Coprime (orderOf g) := by
  by_contra hn
  obtain ⟨p,hp,hpk,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have := prime_dvd_order_ge_eleven hsmall g hp hpd
  have := Nat.le_of_dvd hk hpk
  omega

theorem exponentProduct_mod_iff {G : Type*} [Group G] (g : G) (e f k l : ℕ) :
    ((e : ZMod (orderOf g)) * (k : ZMod (orderOf g)) =
    (f : ZMod (orderOf g)) * (l : ZMod (orderOf g))) ↔ (g ^ e) ^ k = (g ^ f) ^ l := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, ← pow_mul, ← pow_mul,
    pow_eq_pow_iff_modEq]

/-- The exact blocking relation transported to a list of units. -/
def unitBlocked8 {m : ℕ} (a : Fin 8 → (ZMod m)ˣ) : Prop :=
  ∀ i, ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 8 ∧
    (a i : ZMod m) * (8 : ZMod m) = (a j : ZMod m) * (k : ZMod m)

/-- Generic bridge to the exact composite-order catalogue statement.
The unit solver can use injectivity and the fully blocked hypothesis. -/
theorem eightGroup_of_unitSolver {G : Type*} [Group G] [Finite G]
    (A : Finset G) (hA : A.card = 8) (g : G)
    (hclass : ∀ x ∈ A, Subgroup.zpowers x = Subgroup.zpowers g)
    (hblock : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 8 ∧ b ^ 8 = a ^ k)
    (solver : ∀ (u : Fin 8 → (ZMod (orderOf g))ˣ), Function.Injective u → unitBlocked8 u →
      ∃ σ : Equiv.Perm (Fin 8),
        Function.Injective (fun i => (u (σ i) : ZMod (orderOf g)) * ((i.val+1 : ℕ) : ZMod (orderOf g)))) :
    ∃ a : Fin 8 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 8 => a i ^ (i.val + 1)) := by
  classical
  let enum : Fin 8 ≃ A := (Finset.equivFinOfCardEq hA).symm
  let b (i : Fin 8) : G := (enum i).val
  have hb : Function.Injective b := Subtype.val_injective.comp enum.injective
  have hr : Set.range b = (A : Set G) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (enum i).property
    · intro hx
      exact ⟨enum.symm ⟨x,hx⟩, by simp [b]⟩
  have genus (i : Fin 8) := hclass (b i) (enum i).property
  choose e he using fun i => generatorExponentExists (genus i)
  let u (i : Fin 8) : (ZMod (orderOf g))ˣ :=
    ZMod.unitOfCoprime (e i) (generatorExponentCoprime ((he i).2.symm ▸ genus i))
  have hu (i : Fin 8) : (u i : ZMod (orderOf g)) = e i := ZMod.coe_unitOfCoprime _ _
  have huinj : Function.Injective u := by
    intro i j hij
    apply hb
    have hres := congrArg (fun z : (ZMod (orderOf g))ˣ => (z : ZMod (orderOf g))) hij
    simp only [hu] at hres
    exact (he i).2.symm.trans ((pow_eq_pow_iff_modEq.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hres)).trans (he j).2)
  have hub : unitBlocked8 u := by
    intro i
    obtain ⟨a,ha,hne,k,hk,hk8,hval⟩ := hblock (b i) (enum i).property
    have hmem : a ∈ Set.range b := hr.symm ▸ (show a ∈ (A : Set G) from ha)
    obtain ⟨j,rfl⟩ := hmem
    refine ⟨j,fun hh => hne (congrArg b hh),k,hk,hk8,?_⟩
    simp only [hu]
    apply (exponentProduct_mod_iff g _ _ _ _).mpr
    simpa only [(he i).2,(he j).2] using hval
  obtain ⟨σ,hprod⟩ := solver u huinj hub
  refine ⟨fun i => b (σ i),hb.comp σ.injective, ?_, ?_⟩
  · rw [← hr]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i, by simp⟩
  · intro i j hij
    apply hprod
    simp only [hu]
    apply (exponentProduct_mod_iff g _ _ _ _).mpr
    simpa only [(he (σ i)).2,(he (σ j)).2] using hij


/-- A composite-ring solver sufficient for the exact size-eight residual. -/
def ExactUnitSolver8 : Prop :=
  ∀ m : ℕ, 8 ^ 2 ≤ m → m < 8 ^ 7 → ¬ m.Prime →
    (∀ p : ℕ, p.Prime → p ∣ m → 11 ≤ p) →
    ∀ u : Fin 8 → (ZMod m)ˣ, Function.Injective u → unitBlocked8 u →
      ∃ σ : Equiv.Perm (Fin 8),
        Function.Injective (fun i => (u (σ i) : ZMod m) * ((i.val+1 : ℕ) : ZMod m))

/-- Exact unfolded signature of arxiv-1811.10503.R2.H2.R1.H1.R1.H2.R1.H1. -/
def CompositeLeaf8 : Prop := ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 9) → ∀ A : Finset G, A.card = 8 →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 8 ∧ b ^ 8 = a ^ k) →
  (∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ a ∈ A, 8 ^ 2 ≤ orderOf a ∧ orderOf a < 8 ^ 7 ∧ ¬(orderOf a).Prime) →
  ∃ a : Fin 8 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin 8 => a i ^ (i.val + 1))

theorem compositeLeaf8_of_exactUnitSolver (solver : ExactUnitSolver8) : CompositeLeaf8 := by
  intro G _ _ hsmall A hA hblock hclass hord
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨hlo,hhi,hcomp⟩ := hord g hg
  exact eightGroup_of_unitSolver A hA g (fun x hx => hclass x hx g hg) hblock
    (solver (orderOf g) hlo hhi hcomp (fun _ hp hd => prime_dvd_order_ge_eleven hsmall g hp hd))

end SunN8

namespace SunN8
theorem roughOrderBounds {m : ℕ} (hm : 64 ≤ m) (hc : ¬ m.Prime)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → 11 ≤ p) : 121 ≤ m ∧ m.Coprime 210 := by
  refine ⟨?_, ?_⟩
  · have h := hp _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
    have hb := Nat.minFac_sq_le_self (show 0 < m by omega) hc
    nlinarith
  · by_contra h
    obtain ⟨p, hpp, hpm, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hlarge := hp p hpp hpm
    have hle : p < 211 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
    let f : Fin 211 := ⟨p, hle⟩
    have hfinite : ∀ k : Fin 211, 11 ≤ k.val → k.val.Prime → ¬ k.val ∣ 210 := by decide +kernel
    exact hfinite f hlarge hpp hd

theorem roughCoefficientCoprime (m : ℕ) (hp : ∀ p : ℕ, p.Prime → p ∣ m → 11 ≤ p)
    (i : Fin 8) : (i.val + 1).Coprime m := by
  by_contra h
  obtain ⟨p, hpp, hpi, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hlarge := hp p hpp hpm
  have hb := Nat.le_of_dvd (Nat.zero_lt_succ i.val) hpi
  exact (by omega : False)

theorem exactUnitSolver8_of_rough (h :
    ∀ m : ℕ, 121 ≤ m → m.Coprime 210 → ¬ m.Prime →
    ∀ a : Fin 8 → (ZMod m)ˣ, Function.Injective a →
      ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i =>
        (a (σ i) : ZMod m) * ((i.val + 1 : ℕ) : ZMod m))) :
    ExactUnitSolver8 := by
  intro m hm _ hc hp a ha _
  obtain ⟨hm', hp'⟩ := roughOrderBounds hm hc hp
  exact h m hm' hp' hc a ha

end SunN8

namespace SunN7.SupportGrowth
open OMA.MO316921
open scoped BigOperators
def signedWeight8 {F : Type*} [Group F] [DecidableEq F] (c : Fin 8 → F) (x y : F) : ℕ :=
  (Finset.univ.filter fun v : DistinctPair (Fin 8) => x * c v.val.1 = y * c v.val.2).card
def signedBonus8 {F : Type*} [Group F] [DecidableEq F] (c : Fin 8 → F) (x y : F) : ℤ :=
  (signedWeight8 c x y : ℤ) - 1
theorem signedWeight8_symm {F : Type*} [Group F] [DecidableEq F] (c : Fin 8 → F) (x y : F) :
    signedWeight8 c x y = signedWeight8 c y x := by
  let sw (v : DistinctPair (Fin 8)) : DistinctPair (Fin 8) := ⟨(v.val.2,v.val.1),v.property.symm⟩
  have hsw (v : DistinctPair (Fin 8)) : sw (sw v) = v := by cases v; rfl
  unfold signedWeight8
  apply Finset.card_bij (fun v _ => sw v)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ,true_and] at hv ⊢
    exact hv.symm
  · intro a ha b hb e
    simpa only [hsw] using congrArg sw e
  · intro v hv
    refine ⟨sw v,?_,hsw v⟩
    simp only [Finset.mem_filter, Finset.mem_univ,true_and] at hv ⊢
    exact hv.symm
theorem signedBonus8_symm {F : Type*} [Group F] [DecidableEq F] (c : Fin 8 → F) (x y : F) :
    signedBonus8 c x y = signedBonus8 c y x := by simp [signedBonus8,signedWeight8_symm c x y]
theorem signedBonus8_invariant {F : Type*} [Group F] [DecidableEq F] (c : Fin 8 → F) (k x y : F) :
    signedBonus8 c (k*x) (k*y) = signedBonus8 c x y := by
  simp only [signedBonus8,signedWeight8,mul_assoc,mul_right_inj]
theorem sum_signedBonus8 {F : Type*} [Group F] [DecidableEq F] (c a : Fin 8 → F) :
    (∑ u ∈ (Finset.univ.filter fun u : DistinctPair (Fin 8) => u.val.1 < u.val.2),
      (signedWeight8 c (a u.val.1) (a u.val.2) : ℤ)) =
      28 + pairScore (signedBonus8 c) (List.ofFn a) := by
  let I := Finset.univ.filter fun u : DistinctPair (Fin 8) => u.val.1 < u.val.2
  have hI : I.card = 28 := by decide +kernel
  let P := (Finset.univ : Finset (Fin 8)).offDiag.filter (fun p => p.1 < p.2)
  let g (i j : Fin 8) := signedBonus8 c (a i) (a j)
  have hb : (∑ u ∈ I, g u.val.1 u.val.2) = ∑ z ∈ P, g z.1 z.2 := by
    apply Finset.sum_bij (fun u _ => u.val)
    · intro u hu
      simpa [I,P,Finset.mem_offDiag,u.property] using hu
    · intro a _ b _ he
      exact Subtype.ext he
    · intro z hz
      have hz' : z.1 < z.2 := (Finset.mem_filter.mp hz).2
      exact ⟨⟨z,ne_of_lt hz'⟩,by simpa [I] using hz',rfl⟩
    · intros
      rfl
  rw [pairScore_sum_offDiag _ g (fun i j => signedBonus8_symm c (a i) (a j))] at hb
  have hp : ((Finset.univ : Finset (Fin 8)).toList).Perm (List.finRange 8) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) (List.nodup_finRange _)
    ext i
    simp
  have hfin : (List.finRange 8).map a = List.ofFn a := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_ofFn]
      congr 1
  have hperm : pairScore g (Finset.univ : Finset (Fin 8)).toList =
      pairScore (signedBonus8 c) (List.ofFn a) := by
    rw [show g = (fun i j => signedBonus8 c (a i) (a j)) from rfl, pairScore_map_general]
    rw [← hfin]
    exact pairScore_perm _ (signedBonus8_symm c) (hp.map a)
  change (∑ u ∈ I, (signedWeight8 c (a u.val.1) (a u.val.2) : ℤ)) = _
  rw [← hperm, ← hb]
  simp only [g,signedBonus8, Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul,mul_one,hI]
  omega
theorem signedBonus8_small_solves {F : Type*} [Group F] [DecidableEq F]
    (c a : Fin 8 → F) (h : pairScore (signedBonus8 c) (List.ofFn a) < 28) :
    ∃ π : Equiv.Perm (Fin 8), Function.Injective (fun i => a (π i) * c i) := by
  apply exists_injective_of_collision_weight_lt (fun i j => a i * c j)
  have hh := sum_signedBonus8 c a
  rw [← Nat.cast_sum] at hh
  change (∑ u ∈ (Finset.univ.filter fun u : DistinctPair (Fin 8) => u.val.1 < u.val.2),
    signedWeight8 c (a u.val.1) (a u.val.2)) < _
  simp only [Fintype.card_fin]
  omega
end SunN7.SupportGrowth

open SunN7.SupportGrowth
namespace SunN8
abbrev castUnit {m : ℕ} (k : ℕ) : (ZMod m)ˣ :=
  if h : k.Coprime m then ZMod.unitOfCoprime k h else 1

theorem castUnit_val {m k : ℕ} (h : k.Coprime m) : (castUnit (m := m) k : ZMod m) = k := by
  unfold castUnit
  rw [dif_pos h, ZMod.coe_unitOfCoprime]

theorem coefficientsCoprime_of_rough (m : ℕ) (h : m.Coprime 210) (i : Fin 8) :
    (i.val+1).Coprime m := by
  by_contra hn
  obtain ⟨p,hp,hpd,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hg := Nat.le_of_dvd (Nat.zero_lt_succ i.val) hpd
  have hlt : p < 9 := by omega
  have hh : ∀ j : Fin 9, j.val.Prime → j.val ∣ 210 := by decide +kernel
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hh ⟨p,hlt⟩ hp⟩) h

def coefUnits8 (m : ℕ) (h : m.Coprime 210) (i : Fin 8) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime (i.val+1) (coefficientsCoprime_of_rough m h i)

def fiveUnitRows (m : ℕ) : List (List (ZMod m)ˣ) := genericNatRows8.map (List.map castUnit)

theorem five_unitRows_cast {m : ℕ} [NeZero m] (hc : m.Coprime 210)
    {r : List (ZMod m)ˣ} (hr : r ∈ fiveUnitRows m) :
    ∃ s ∈ fiveRows, r.map (fun a : (ZMod m)ˣ => (a : ZMod m)) =
      s.1.map (fun n : ℕ => (n : ZMod m)) := by
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hr
  have hh : fiveRows.map Prod.fst = genericNatRows8 := rfl
  rw [← hh] at ht
  obtain ⟨s,hs,he'⟩ := List.mem_map.mp ht
  refine ⟨s,hs,?_⟩
  rw [← he, ← he', List.map_map]
  apply List.map_congr_left
  intro k hk
  apply castUnit_val
  have hdiv : ∀ s ∈ fiveRows, ∀ k ∈ s.1, k ∣ 210^5 := by decide +kernel
  exact ((hc.pow_right 5).coprime_dvd_right (hdiv s hs k hk)).symm

theorem roughSolver_of_denseFive (cover : ∀ m : ℕ, 121 ≤ m → ∀ hc : m.Coprime 210, ¬m.Prime →
      ∀ a : Fin 8 → (ZMod m)ˣ, Function.Injective a →
      28 ≤ pairScore (signedBonus8 (coefUnits8 m hc)) (List.ofFn a) →
      ScaleCovered8 (fiveUnitRows m) (List.ofFn a)) : ExactUnitSolver8 := by
  apply exactUnitSolver8_of_rough
  intro m hm hc hp a ha
  letI : NeZero m := ⟨by omega⟩
  letI : LinearOrder (ZMod m)ˣ :=
    LinearOrder.lift' (fun x : (ZMod m)ˣ => (x : ZMod m).val) (ZMod.val_injective m |>.comp Units.val_injective)
  let c := coefUnits8 m hc
  have hcoeff : ∀ i, (c i : ZMod m) = (i.val + 1 : ℕ) := by
    intro i
    exact ZMod.coe_unitOfCoprime _ _
  suffices ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i => a (σ i) * c i) by
    obtain ⟨σ,hs⟩ := this
    refine ⟨σ,?_⟩
    have h := Units.val_injective.comp hs
    simpa only [Function.comp_def,Units.val_mul,hcoeff] using h
  by_cases h : pairScore (signedBonus8 c) (List.ofFn a) < 28
  · exact signedBonus8_small_solves c a h
  apply lift_denseTable_perm8 a c (fiveUnitRows m) (cover m hm hc hp a ha (not_lt.mp h))
  intro r hr b hb
  obtain ⟨s,hs,he⟩ := five_unitRows_cast hc hr
  apply fiveRows_perm_adapter hm hc hp s hs b c _ hcoeff
  rw [← he, ← hb, List.map_ofFn]
  rfl

end SunN8

open Function
open SunN7.SupportGrowth
namespace SunN8

theorem denseGroup8 {F : Type*} [Group F] [DecidableEq F] [LinearOrder F]
    (c a : Fin 8 → F) (ha : Injective a)
    (tab : ℕ → List (List F)) (init : [1] ∈ tab 1)
    (cutoff : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ tab n,
      pairScore (signedBonus8 c) r - (r.length : ℤ) < ((n+1).choose 2 : ℕ))
    (extRows : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ tab n, ∀ j : F,
      j ∉ r → (∃ x ∈ r, signedBonus8 c j x ≠ -1) →
      (((n+1).choose 2 : ℕ) : ℤ) ≤ pairScore (signedBonus8 c) (j::r) →
        ScaleCovered8 (tab (n+1)) (j::r))
    (hdense : 28 ≤ pairScore (signedBonus8 c) (List.ofFn a)) :
    ScaleCovered8 (tab 8) (List.ofFn a) := by
  apply dense_pruned8 _ (signedBonus8_symm c) (signedBonus8_invariant c)
    tab init cutoff extRows (m := 8) (by decide) (by decide) (List.ofFn a)
    (by simp) (List.nodup_ofFn.mpr ha)
  exact hdense

def GenericStageTables8 (m : ℕ) (n : ℕ) : List (List (ZMod m)ˣ) :=
  (genericNatRows n).map (List.map castUnit)

theorem genericStage_init8 (m : ℕ) : [1] ∈ GenericStageTables8 m 1 := by
  have h : castUnit (m := m) 1 = 1 := by
    apply Units.val_injective
    simpa using castUnit_val (Nat.coprime_one_left m)
  simp [GenericStageTables8,genericNatRows,genericNatRows1,h]

def ExceptionModuli8 : List ℕ := [121,143,187,209,221,247,253]
def DenseStagesVerified8 (m : ℕ) (c : Fin 8 → (ZMod m)ˣ) (tab : ℕ → List (List (ZMod m)ˣ)) : Prop :=
  [1] ∈ tab 1 ∧
    (∀ n, 1 ≤ n → n < 8 → ∀ r ∈ tab n,
      pairScore (signedBonus8 c) r - (r.length : ℤ) < ((n+1).choose 2 : ℕ)) ∧
    (∀ n, 1 ≤ n → n < 8 → ∀ r ∈ tab n, ∀ j : (ZMod m)ˣ,
      j ∉ r → (∃ x ∈ r, signedBonus8 c j x ≠ -1) →
      (((n+1).choose 2 : ℕ) : ℤ) ≤ pairScore (signedBonus8 c) (j::r) →
      ScaleCovered8 (tab (n+1)) (j::r)) ∧
    (∀ r ∈ tab 8, ScaleCovered8 (fiveUnitRows m) r)

theorem roughSolver_of_replay
    (normal : ∀ m, 121 ≤ m → ∀ hc : m.Coprime 210, ¬m.Prime → m ∉ ExceptionModuli8 →
      DenseStagesVerified8 m (coefUnits8 m hc) (GenericStageTables8 m))
    (special : ∀ m, 121 ≤ m → ∀ hc : m.Coprime 210, ¬m.Prime → m ∈ ExceptionModuli8 →
      ∃ tab, DenseStagesVerified8 m (coefUnits8 m hc) tab) :
    CompositeLeaf8 := by
  apply compositeLeaf8_of_exactUnitSolver
  apply roughSolver_of_denseFive
  intro m hm hc hp a ha hd
  letI : NeZero m := ⟨by omega⟩
  letI : LinearOrder (ZMod m)ˣ :=
    LinearOrder.lift' (fun x : (ZMod m)ˣ => (x : ZMod m).val) (ZMod.val_injective m |>.comp Units.val_injective)
  obtain ⟨tab,hinit,hc',he,ht⟩ : ∃ tab, DenseStagesVerified8 m (coefUnits8 m hc) tab := by
    by_cases hx : m ∈ ExceptionModuli8
    · exact special m hm hc hp hx
    · exact ⟨_,normal m hm hc hp hx⟩
  obtain ⟨k,r,hr,hk⟩ := denseGroup8 _ a ha tab hinit hc' he hd
  obtain ⟨l,t,ht',hl⟩ := ht r hr
  refine ⟨l*k,t,ht',?_⟩
  have h := (hk.map (l * ·)).trans hl
  simpa [List.map_map,Function.comp_def,mul_assoc] using h
end SunN8

namespace SunN8

theorem foldGrowthGcd_dvd_iff (z : List ℕ) (a k : ℕ) :
    k ∣ z.foldl Nat.gcd a ↔ k ∣ a ∧ ∀ x ∈ z, k ∣ x := by
  induction z generalizing a with
  | nil => simp
  | cons x z ih =>
    simp only [List.foldl_cons, ih, Nat.dvd_gcd_iff, List.mem_cons,
      forall_eq_or_imp, and_assoc]

theorem primitiveGrowth_scalePerm {m : ℕ} (z : List ℕ) (hn : z ≠ [])
    (hc : ∀ x ∈ z, x.Coprime m) :
    ∃ u : (ZMod m)ˣ, (z.map (castUnit (m := m))).Perm
      ((primitiveGrowth z).map (fun x => u * castUnit (m := m) x)) := by
  let g := z.foldl Nat.gcd 0
  have hg (x : ℕ) (hx : x ∈ z) : g ∣ x :=
    ((foldGrowthGcd_dvd_iff z 0 g).mp (dvd_refl g)).2 x hx
  have hgc : g.Coprime m := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil z hn
    exact (hc x hx).of_dvd_left (hg x hx)
  let u := castUnit (m := m) g
  refine ⟨u, ?_⟩
  have he : z.map (castUnit (m := m)) =
      (z.map (· / g)).map (fun x => u * castUnit (m := m) x) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    change castUnit (m := m) x = castUnit (m := m) g * castUnit (m := m) (x / g)
    apply Units.ext
    rw [Units.val_mul, castUnit_val (hc x hx), castUnit_val hgc,
      castUnit_val ((hc x hx).of_dvd_left (Nat.div_dvd_of_dvd (hg x hx))),
      ← Nat.cast_mul, Nat.mul_div_cancel' (hg x hx)]
  rw [he]
  unfold primitiveGrowth
  exact (List.perm_insertionSort _ _).symm.map _

theorem castUnit_mul_of_coprime {m a b : ℕ} (ha : a.Coprime m) (hb : b.Coprime m) :
    castUnit (m := m) (a*b) = castUnit (m := m) a * castUnit (m := m) b := by
  apply Units.ext
  rw [Units.val_mul, castUnit_val (ha.mul_left hb), castUnit_val ha, castUnit_val hb, Nat.cast_mul]

theorem buildRawGrowth_scale_eq {m x : ℕ} {q : ℕ × ℕ} {r : List ℕ}
    (u : (ZMod m)ˣ) (hq₁ : q.1.Coprime m) (hq₂ : q.2.Coprime m)
    (hx : x.Coprime m) (hr : ∀ t ∈ r, t.Coprime m) :
    ((u * castUnit (m := m) x) * (castUnit (m := m) q.1 / castUnit (m := m) q.2)
      :: r.map (fun t => u * castUnit (m := m) t)) =
    (buildRawGrowth r x q).map
      (fun t => (u / castUnit (m := m) q.2) * castUnit (m := m) t) := by
  unfold buildRawGrowth
  simp only [List.map_cons, List.map_map, List.cons.injEq]
  constructor
  · rw [castUnit_mul_of_coprime hx hq₁]
    simp only [div_eq_mul_inv]
    ac_rfl
  · apply List.map_congr_left
    intro t ht
    change u * castUnit (m := m) t =
      u / castUnit (m := m) q.2 * castUnit (m := m) (t * q.2)
    rw [castUnit_mul_of_coprime (hr t ht) hq₂]
    rw [mul_comm (castUnit (m := m) t) (castUnit (m := m) q.2), ← mul_assoc,
      div_mul_cancel]

theorem primitiveGrowth_extensionPerm {m x : ℕ} {q : ℕ × ℕ} {r : List ℕ}
    (u : (ZMod m)ˣ) (hq₁ : q.1.Coprime m) (hq₂ : q.2.Coprime m)
    (hx : x.Coprime m) (hr : ∀ t ∈ r, t.Coprime m) :
    ∃ v : (ZMod m)ˣ,
      ((u * castUnit (m := m) x) * (castUnit (m := m) q.1 / castUnit (m := m) q.2)
        :: r.map (fun t => u * castUnit (m := m) t)).Perm
      ((primitiveGrowth (buildRawGrowth r x q)).map (fun t => v * castUnit (m := m) t)) := by
  let z := buildRawGrowth r x q
  have hzc (t : ℕ) (ht : t ∈ z) : t.Coprime m := by
    change t ∈ x*q.1 :: r.map (·*q.2) at ht
    rcases List.mem_cons.mp ht with h | h
    · exact h ▸ hx.mul_left hq₁
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact (hr j hj).mul_left hq₂
  obtain ⟨w,hw⟩ := primitiveGrowth_scalePerm z (by simp [z, buildRawGrowth]) hzc
  let c := u / castUnit (m := m) q.2
  refine ⟨c*w, ?_⟩
  rw [buildRawGrowth_scale_eq u hq₁ hq₂ hx hr]
  have hw' := hw.map (c * ·)
  simpa only [List.map_map, Function.comp_def, mul_assoc, z, c] using hw'

open SunN7.SupportGrowth
theorem pairScore_buildRawGrowth {m x : ℕ} {q : ℕ × ℕ} {r : List ℕ}
    (u : (ZMod m)ˣ) (g : (ZMod m)ˣ → (ZMod m)ˣ → ℤ)
    (hg : ∀ k x y, g (k*x) (k*y) = g x y)
    (hq₁ : q.1.Coprime m) (hq₂ : q.2.Coprime m)
    (hx : x.Coprime m) (hr : ∀ t ∈ r, t.Coprime m) :
    pairScore g (((u * castUnit (m := m) x) *
      (castUnit (m := m) q.1 / castUnit (m := m) q.2)) ::
        r.map (fun t => u * castUnit (m := m) t)) =
    pairScore (fun a b => g (castUnit (m := m) a) (castUnit (m := m) b))
      (buildRawGrowth r x q) := by
  rw [buildRawGrowth_scale_eq u hq₁ hq₂ hx hr]
  calc
    _ = pairScore g ((buildRawGrowth r x q).map (castUnit (m := m))) := by
      simpa only [List.map_map, Function.comp_def] using
        pairScore_mulLeft_invariant g hg (u / castUnit (m := m) q.2)
          ((buildRawGrowth r x q).map (castUnit (m := m)))
    _ = _ := (pairScore_map_general _ _ _).symm

theorem genericGrowth_stage_step {m n x : ℕ} {q : ℕ × ℕ} {r : List ℕ}
    {j : (ZMod m)ˣ} (c : Fin 8 → (ZMod m)ˣ)
    (hj : j = castUnit (m := m) x * (castUnit (m := m) q.1 / castUnit (m := m) q.2))
    (hne : j ∉ r.map (castUnit (m := m)))
    (hq₁ : q.1.Coprime m) (hq₂ : q.2.Coprime m)
    (hx : x.Coprime m) (hr : ∀ t ∈ r, t.Coprime m)
    (hc : genericGrowthCandidate n (genericNatRows (n+1)) (buildRawGrowth r x q) = true)
    (hb : ∀ a ∈ buildRawGrowth r x q, ∀ b ∈ buildRawGrowth r x q,
      signedBonus8 c (castUnit (m := m) a) (castUnit (m := m) b) ≤ genericPairBound a b)
    (hd : (((n+1).choose 2 : ℕ) : ℤ) ≤ pairScore (signedBonus8 c)
      (j :: r.map (castUnit (m := m)))) :
    ScaleCovered8 (GenericStageTables8 m (n+1)) (j :: r.map (castUnit (m := m))) := by
  subst j
  have he := buildRawGrowth_scale_eq (1 : (ZMod m)ˣ) hq₁ hq₂ hx hr
  simp only [one_mul] at he
  have hnd : x*q.1 ∉ r.map (·*q.2) := by
    intro hm
    have hh := (List.cons.inj he).1
    have ht := (List.cons.inj he).2
    rw [hh, ht] at hne
    exact hne (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have hsc := pairScore_buildRawGrowth (1 : (ZMod m)ˣ) (signedBonus8 c)
    (signedBonus8_invariant c) hq₁ hq₂ hx hr
  simp only [one_mul] at hsc
  rw [hsc] at hd
  have hle := pairScore_mono_of_mem
    (fun a b => signedBonus8 c (castUnit (m := m) a) (castUnit (m := m) b))
      genericPairBound (buildRawGrowth r x q) hb
  have hnot : ¬ pairScore genericPairBound (buildRawGrowth r x q) <
      (((n+1).choose 2 : ℕ) : ℤ) := by omega
  unfold genericGrowthCandidate at hc
  have hcontains : ((buildRawGrowth r x q).tail.contains ((buildRawGrowth r x q).headD 0)) = false := by
    simpa [buildRawGrowth] using hnd
  rw [hcontains] at hc
  simp only [Bool.false_eq_true, if_false, decide_eq_false_iff_not.mpr hnot,
    Bool.false_or] at hc
  have hchild := List.contains_iff_mem.mp hc
  obtain ⟨v, hp⟩ := primitiveGrowth_extensionPerm
    (1 : (ZMod m)ˣ) hq₁ hq₂ hx hr
  simp only [one_mul] at hp
  refine ⟨v⁻¹, (primitiveGrowth (buildRawGrowth r x q)).map (castUnit (m := m)), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨_,hchild,rfl⟩
  · have hh := hp.map (v⁻¹ * ·)
    simpa only [List.map_map, Function.comp_def, inv_mul_cancel_left] using hh

end SunN8

namespace SunN8
def stripSmall8 (d : ℕ) : ℕ := d / Nat.gcd d (210^4)
theorem rough_dvd_strip8 {m d : ℕ} (hc : m.Coprime 210) (hd : m ∣ d) :
    m ∣ stripSmall8 d := by
  have hgd := Nat.gcd_dvd_left d (210^4)
  have hcop := (hc.pow_right 4).coprime_dvd_right (Nat.gcd_dvd_right d (210^4))
  have he : stripSmall8 d * Nat.gcd d (210^4) = d := Nat.div_mul_cancel hgd
  exact hcop.dvd_of_dvd_mul_right (he.symm ▸ hd)

theorem exception_odd_and_small8 {r : ℕ} (he : r ∈ ExceptionModuli8) :
    r % 2 = 1 ∧ r < 257 := by
  have h : ∀ r ∈ ExceptionModuli8, r % 2 = 1 ∧ r < 257 := by
    unfold ExceptionModuli8
    decide +kernel
  exact h r he

theorem exception_dvd_eq8 {m r : ℕ} (hm : 121 ≤ m) (he : r ∈ ExceptionModuli8) (hd : m ∣ r) :
    m = r := by
  obtain ⟨ho,hs⟩ := exception_odd_and_small8 he
  obtain ⟨k,hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz, hk] at ho
  have hk2 : k ≠ 2 := by
    intro hz
    simp [hz, hk, Nat.mul_mod] at ho
  by_cases h : k = 1
  · simp [h,hk]
  have hk3 : 3 ≤ k := by omega
  have hlarge := Nat.mul_le_mul hm hk3
  omega

theorem generic_rough_not_dvd8 {m d : ℕ} (hm : 121 ≤ m) (hc : m.Coprime 210)
    (hp : ¬m.Prime) (hnot : m ∉ ExceptionModuli8)
    (hb : (0 < stripSmall8 d ∧ stripSmall8 d < 121) ∨ (stripSmall8 d).Prime ∨ stripSmall8 d ∈ ExceptionModuli8) :
    ¬ m ∣ d := by
  intro hd
  have hs := rough_dvd_strip8 hc hd
  rcases hb with he | he | he
  · have hl := Nat.le_of_dvd he.1 hs
    omega
  · rcases he.eq_one_or_self_of_dvd m hs with h1 | h2
    · omega
    · exact hp (h2.symm ▸ he)
  · have heq := exception_dvd_eq8 hm he hs
    exact hnot (heq.symm ▸ he)
theorem rough_not_dvd_if_strip_small_or_prime8 {m d : ℕ} (hm : 121 ≤ m)
    (hc : m.Coprime 210) (hp : ¬m.Prime)
    (hb : (0 < stripSmall8 d ∧ stripSmall8 d < 121) ∨ (stripSmall8 d).Prime) :
    ¬ m ∣ d := by
  intro hd
  have hs := rough_dvd_strip8 hc hd
  rcases hb with he | he
  · have hl := Nat.le_of_dvd he.1 hs
    omega
  · rcases he.eq_one_or_self_of_dvd m hs with h1 | h2
    · omega
    · exact hp (h2.symm ▸ he)

end SunN8

open SunN7.SupportGrowth
namespace SunN8
theorem genericNatRows_smooth : ∀ n : Fin 9, ∀ r ∈ genericNatRows n.val, ∀ x ∈ r, x ∣ 210^8 := by
  decide +kernel
theorem genericNatRows_coprime {m n : ℕ} (hc : m.Coprime 210) (hn : n ≤ 8)
    {r : List ℕ} (hr : r ∈ genericNatRows n) :
    ∀ x ∈ r, x.Coprime m := by
  intro x hx
  exact ((hc.pow_right 8).coprime_dvd_right
    (genericNatRows_smooth ⟨n,by omega⟩ r hr x hx)).symm

theorem genericUnitStage_cutoff8 {m : ℕ} {c : Fin 8 → (ZMod m)ˣ}
    (cap : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r, ∀ y ∈ r,
      signedBonus8 c (castUnit x) (castUnit y) ≤ parentPairBound x y) :
    ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ GenericStageTables8 m n,
      pairScore (signedBonus8 c) r - (r.length : ℤ) < ((n+1).choose 2 : ℕ) := by
  intro n hn hn8 r hr
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hr
  rw [← he]
  exact liftedCutoff_of_pairBounds castUnit (signedBonus8 c) parentPairBound t n
    (cap n hn hn8 t ht) (cutoff_parent_all n hn hn8 t ht)

theorem genericUnitStage_terminal8 {m : ℕ} :
    ∀ r ∈ GenericStageTables8 m 8, ScaleCovered8 (fiveUnitRows m) r := by
  intro r hr
  change r ∈ fiveUnitRows m at hr
  exact ⟨1,r,hr,by simp⟩

end SunN8

open scoped BigOperators
namespace SunN8
open OMA.MO316921 SunN7
def growthRatioList {U : Type*} [CommGroup U] (c : Fin 8 → U) : List U :=
  ((List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => i != j).map fun j => c j / c i)

theorem ratio_mem_growthRatioList {U : Type*} [CommGroup U] (c : Fin 8 → U)
    (i j : Fin 8) (h : i ≠ j) : c j / c i ∈ growthRatioList c := by
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
  simp [h]

theorem ratio_mem_of_weight_pos {U : Type*} [CommGroup U] [DecidableEq U]
    (c : Fin 8 → U) {q : U} (h : 0 < unitRatioWeight c q) :
    q ∈ growthRatioList c := by
  obtain ⟨⟨⟨i,j⟩,hne⟩,hv⟩ := Finset.card_pos.mp h
  have he : c j / c i = q := (Finset.mem_filter.mp hv).2
  rw [← he]
  exact ratio_mem_growthRatioList c i j hne

theorem growth_neighbor_of_signed {U : Type*} [CommGroup U] [DecidableEq U]
    (c : Fin 8 → U) (x y : U)
    (h : ((unitRatioWeight c (x / y) : ℕ) : ℤ) - 1 ≠ -1) :
    x ∈ (growthRatioList c).map (y * ·) := by
  have hpos : 0 < unitRatioWeight c (x / y) := by omega
  refine List.mem_map.mpr ⟨x / y, ratio_mem_of_weight_pos c hpos, ?_⟩
  rw [mul_comm, div_mul_cancel]

theorem growth_neighbor_rows {U : Type*} [CommGroup U] [DecidableEq U]
    (c : Fin 8 → U) (x : U) (r : List U)
    (h : ∃ y ∈ r, ((unitRatioWeight c (x / y) : ℕ) : ℤ) - 1 ≠ -1) :
    x ∈ r.flatMap (fun y => (growthRatioList c).map (y * ·)) := by
  obtain ⟨y, hy, hb⟩ := h
  exact List.mem_flatMap.mpr ⟨y,hy,growth_neighbor_of_signed c x y hb⟩

end SunN8

namespace SunN8
open OMA.MO316921
def coeffNat8 (i : Fin 8) : ℕ := i.val + 1
def coeffRat8 (v : DistinctPair (Fin 8)) : ℚ :=
  (coeffNat8 v.val.2 : ℚ) / (coeffNat8 v.val.1 : ℚ)

theorem cast_cross_inj_small {m a b c d : Nat} (hm : 121 ≤ m)
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8)
    (he : (a : ZMod m) * (d : ZMod m) = (c : ZMod m) * (b : ZMod m)) :
    a*d = c*b := by
  rw [← Nat.cast_mul, ← Nat.cast_mul] at he
  have hmcd := (ZMod.natCast_eq_natCast_iff (a*d) (c*b) m).mp he
  have h1 : a*d < m := lt_of_le_of_lt (Nat.mul_le_mul ha hd) (by omega)
  have h2 : c*b < m := lt_of_le_of_lt (Nat.mul_le_mul hc hb) (by omega)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hmcd

theorem reduced_small_cross_eq {m a b c d : Nat} (hm : 121 ≤ m)
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) (ha0 : 0 < a)
    (hcopAB : a.Coprime b) (hcopCD : c.Coprime d)
    (he : (a : ZMod m) * (d : ZMod m) = (c : ZMod m) * (b : ZMod m)) :
    a=c ∧ b=d := by
  have e := cast_cross_inj_small hm ha hb hc hd he
  have h1 : a ∣ c := hcopAB.dvd_of_dvd_mul_right (e ▸ dvd_mul_right a d)
  have h2 : c ∣ a := hcopCD.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right c b)
  have h : a=c := Nat.dvd_antisymm h1 h2
  rw [← h] at e
  exact ⟨h, (Nat.mul_left_cancel ha0 e).symm⟩

theorem coeffRat8_reduce_iff {m : ℕ} (hm : 121 ≤ m)
    (c : Fin 8 → (ZMod m)ˣ)
    (hc : ∀ i, (c i : ZMod m) = (coeffNat8 i : ZMod m))
    (a b : DistinctPair (Fin 8)) :
    c a.val.2 / c a.val.1 = c b.val.2 / c b.val.1 ↔ coeffRat8 a = coeffRat8 b := by
  have hn (i : Fin 8) : (coeffNat8 i : ℚ) ≠ 0 := by
    exact ne_of_gt (by unfold coeffNat8; positivity)
  have hle (i : Fin 8) : coeffNat8 i ≤ 8 := by
    unfold coeffNat8
    omega
  rw [div_eq_div_iff_mul_eq_mul]
  unfold coeffRat8
  rw [div_eq_div_iff (hn _) (hn _)]
  constructor
  · intro e
    have hz := congrArg (fun (u : (ZMod m)ˣ) => (u : ZMod m)) e
    simp only [Units.val_mul, hc] at hz
    have hn := cast_cross_inj_small hm (hle _) (hle _) (hle _) (hle _) hz
    exact_mod_cast hn
  · intro e
    have he : coeffNat8 a.val.2 * coeffNat8 b.val.1 =
        coeffNat8 b.val.2 * coeffNat8 a.val.1 := by exact_mod_cast e
    apply Units.val_injective
    simp only [Units.val_mul, hc, ← Nat.cast_mul, he]

def rationalCoeffWeight8 (r : ℚ) : ℕ :=
  (Finset.univ.filter (fun v : DistinctPair (Fin 8) => coeffRat8 v = r)).card

theorem unitRatioWeight_eq_rational8 {m : ℕ} (hm : 121 ≤ m)
    (c : Fin 8 → (ZMod m)ˣ)
    (hc : ∀ i, (c i : ZMod m) = (coeffNat8 i : ZMod m))
    (q : (ZMod m)ˣ) (i : DistinctPair (Fin 8))
    (hi : c i.val.2 / c i.val.1 = q) :
    unitRatioWeight c q = rationalCoeffWeight8 (coeffRat8 i) := by
  unfold unitRatioWeight rationalCoeffWeight8
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hi]
  exact coeffRat8_reduce_iff hm c hc j i

open SunN7.SupportGrowth
theorem signedWeight_eq_unitRatioWeight8 {U : Type*} [CommGroup U] [DecidableEq U]
    (c : Fin 8 → U) (x y : U) :
    signedWeight8 c x y = unitRatioWeight c (x / y) := by
  unfold signedWeight8 unitRatioWeight
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (c v.val.2) y]
  exact eq_comm

theorem signedBonus_le_cap8 {m : ℕ} (hm : 121 ≤ m)
    (c : Fin 8 → (ZMod m)ˣ)
    (hc : ∀ i, (c i : ZMod m) = (coeffNat8 i : ZMod m))
    (x y : (ZMod m)ˣ) (cap : ℤ) (h0 : -1 ≤ cap)
    (hcap : ∀ i : DistinctPair (Fin 8), c i.val.2 / c i.val.1 = x/y →
      (rationalCoeffWeight8 (coeffRat8 i) : ℤ) - 1 ≤ cap) :
    signedBonus8 c x y ≤ cap := by
  rw [signedBonus8,signedWeight_eq_unitRatioWeight8]
  by_cases hpos : 0 < unitRatioWeight c (x/y)
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
    have hmatch := (Finset.mem_filter.mp hi).2
    rw [unitRatioWeight_eq_rational8 hm c hc (x/y) i hmatch]
    exact hcap i hmatch
  · omega
end SunN8

namespace SunN8
open SunN7.SupportGrowth
theorem genericGrowth_stage_extensions {m : ℕ} (hrough : m.Coprime 210)
    (hqc : ∀ q ∈ coefficientRatios8, q.1 ∣ 210^3 ∧ q.2 ∣ 210^3)
    (hneighbor : ∀ u ∈ growthRatioList (coefUnits8 m hrough),
      u ∈ coefficientRatios8.map (fun q => castUnit q.1 / castUnit q.2))
    (hcheck : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r,
      ∀ q ∈ coefficientRatios8,
      genericGrowthCandidate n (genericNatRows (n+1)) (buildRawGrowth r x q) = true)
    (hcap : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r,
      ∀ q ∈ coefficientRatios8, ∀ a ∈ buildRawGrowth r x q, ∀ b ∈ buildRawGrowth r x q,
      signedBonus8 (coefUnits8 m hrough) (castUnit a) (castUnit b) ≤ genericPairBound a b) :
    ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ GenericStageTables8 m n, ∀ j : (ZMod m)ˣ,
      j ∉ r → (∃ x ∈ r, signedBonus8 (coefUnits8 m hrough) j x ≠ -1) →
      (((n+1).choose 2 : ℕ) : ℤ) ≤ pairScore (signedBonus8 (coefUnits8 m hrough)) (j::r) →
      ScaleCovered8 (GenericStageTables8 m (n+1)) (j::r) := by
  intro n hn hn₈ r hr j hj he hd
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨z,hz,hnz⟩ := he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨u,hu,huj⟩ := List.mem_map.mp (growth_neighbor_of_signed (coefUnits8 m hrough) j
    (castUnit x) (by simpa only [signedBonus8, signedWeight_eq_unitRatioWeight8] using hnz))
  obtain ⟨q,hq,hqu⟩ := List.mem_map.mp (hneighbor u hu)
  have hcop (x : ℕ) (hx : x ∈ s) : x.Coprime m :=
    genericNatRows_coprime hrough (by omega) hs x hx
  have hq₁ := ((hrough.pow_right 3).of_dvd_right (hqc q hq).1).symm
  have hq₂ := ((hrough.pow_right 3).of_dvd_right (hqc q hq).2).symm
  exact genericGrowth_stage_step (coefUnits8 m hrough) (huj.symm.trans (by rw [hqu]))
    hj hq₁ hq₂ (hcop x hx) hcop (hcheck n hn hn₈ s hs x hx q hq)
    (hcap n hn hn₈ s hs x hx q hq) hd
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def coeffWeights8 : List (ℕ × ℕ × ℕ) := [(1,8,1),(1,7,1),(1,6,1),(1,5,1),(1,4,2),(2,7,1),(1,3,2),(3,8,1),(2,5,1),(3,7,1),(1,2,4),(4,7,1),(3,5,1),(5,8,1),(2,3,2),(5,7,1),(3,4,2),(4,5,1),(5,6,1),(6,7,1),(7,8,1),(8,7,1),(7,6,1),(6,5,1),(5,4,1),(4,3,2),(7,5,1),(3,2,2),(8,5,1),(5,3,1),(7,4,1),(2,1,4),(7,3,1),(5,2,1),(8,3,1),(3,1,2),(7,2,1),(4,1,2),(5,1,1),(6,1,1),(7,1,1),(8,1,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def growthGap8 (h : ℕ × ℕ) (z : ℕ × ℕ × ℕ) : ℕ :=
  let a := h.1*z.2.1
  let b := h.2*z.1
  (a-b)+(b-a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def parentRatiosCert8 : List (ℕ × ℕ) := [(1,1),(9,8),(8,7),(7,6),(6,5),(5,4),(4,3),(3,2),(8,5),(5,3),(12,7),(7,4),(16,9),(2,1),(9,4),(16,7),(7,3),(12,5),(5,2),(8,3),(3,1),(16,5),(10,3),(7,2),(4,1),(9,2),(14,3),(5,1),(16,3),(6,1),(7,1),(8,1),(9,1),(10,1),(32,3),(12,1),(14,1),(16,1),(24,1),(32,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def goodParentGap8 (h : ℕ × ℕ) (z : ℕ × ℕ × ℕ) : Bool :=
  if (z.2.2 : ℤ) ≤ parentBoundLookup (128*h.1+h.2)+1 then true
  else let d := stripSmall8 (growthGap8 h z)
       decide ((0 < d ∧ d < 121) ∨ d.Prime)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def goodParentGaps8 (h : ℕ × ℕ) : Bool := coeffWeights8.all (goodParentGap8 h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodParentGap8Chk0 : (((parentRatiosCert8.drop 0).take 8).all goodParentGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodParentGap8Chk1 : (((parentRatiosCert8.drop 8).take 8).all goodParentGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodParentGap8Chk2 : (((parentRatiosCert8.drop 16).take 8).all goodParentGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodParentGap8Chk3 : (((parentRatiosCert8.drop 24).take 8).all goodParentGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodParentGap8Chk4 : (((parentRatiosCert8.drop 32).take 8).all goodParentGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allParentGaps8 : parentRatiosCert8.all goodParentGaps8 = true := by
  conv_lhs => rw [show parentRatiosCert8 = ((parentRatiosCert8.drop 0).take 8) ++ ((parentRatiosCert8.drop 8).take 8) ++ ((parentRatiosCert8.drop 16).take 8) ++ ((parentRatiosCert8.drop 24).take 8) ++ ((parentRatiosCert8.drop 32).take 8) from rfl]
  simp only [List.all_append,goodParentGap8Chk0,goodParentGap8Chk1,goodParentGap8Chk2,goodParentGap8Chk3,goodParentGap8Chk4,Bool.true_and]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentProhibitedResidual8 {h : ℕ × ℕ} {z : ℕ × ℕ × ℕ}
    (hh : h ∈ parentRatiosCert8) (hz : z ∈ coeffWeights8)
    (hw : ¬ (z.2.2 : ℤ) ≤ parentBoundLookup (128*h.1+h.2)+1) :
    let d := stripSmall8 (growthGap8 h z)
    (0 < d ∧ d < 121) ∨ d.Prime := by
  have hgood := List.all_eq_true.mp (List.all_eq_true.mp allParentGaps8 h hh) z hz
  simp only [goodParentGap8, if_neg hw] at hgood
  exact of_decide_eq_true hgood
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def growthRatiosCert8 : List (ℕ × ℕ) := [(1,1),(64,63),(49,48),(36,35),(28,27),(25,24),(21,20),(16,15),(15,14),(35,32),(10,9),(28,25),(9,8),(8,7),(7,6),(32,27),(25,21),(6,5),(60,49),(49,40),(56,45),(5,4),(80,63),(32,25),(9,7),(64,49),(21,16),(4,3),(27,20),(49,36),(48,35),(25,18),(7,5),(45,32),(64,45),(10,7),(36,25),(35,24),(72,49),(40,27),(3,2),(32,21),(49,32),(14,9),(25,16),(63,40),(8,5),(45,28),(80,49),(49,30),(5,3),(42,25),(27,16),(12,7),(7,4),(16,9),(25,14),(9,5),(64,35),(28,15),(15,8),(40,21),(48,25),(27,14),(35,18),(96,49),(63,32),(2,1),(128,63),(49,24),(72,35),(56,27),(25,12),(21,10),(32,15),(15,7),(35,16),(20,9),(56,25),(9,4),(16,7),(7,3),(64,27),(50,21),(12,5),(49,20),(112,45),(5,2),(64,25),(18,7),(128,49),(21,8),(8,3),(27,10),(49,18),(96,35),(25,9),(14,5),(45,16),(128,45),(20,7),(72,25),(35,12),(80,27),(3,1),(64,21),(49,16),(28,9),(25,8),(63,20),(16,5),(45,14),(49,15),(10,3),(84,25),(27,8),(24,7),(7,2),(32,9),(25,7),(18,5),(128,35),(56,15),(15,4),(80,21),(96,25),(27,7),(35,9),(63,16),(4,1),(49,12),(112,27),(25,6),(21,5),(64,15),(30,7),(35,8),(40,9),(112,25),(9,2),(32,7),(14,3),(128,27),(24,5),(49,10),(5,1),(128,25),(36,7),(21,4),(16,3),(27,5),(49,9),(50,9),(28,5),(45,8),(40,7),(35,6),(6,1),(128,21),(49,8),(56,9),(25,4),(63,10),(32,5),(45,7),(98,15),(20,3),(27,4),(48,7),(7,1),(64,9),(50,7),(36,5),(112,15),(15,2),(160,21),(54,7),(70,9),(63,8),(8,1),(49,6),(25,3),(42,5),(128,15),(60,7),(35,4),(80,9),(9,1),(64,7),(28,3),(48,5),(49,5),(10,1),(72,7),(21,2),(32,3),(54,5),(98,9),(56,5),(45,4),(80,7),(35,3),(12,1),(256,21),(49,4),(112,9),(25,2),(63,5),(64,5),(40,3),(27,2),(96,7),(14,1),(128,9),(72,5),(224,15),(15,1),(63,4),(16,1),(49,3),(50,3),(84,5),(256,15),(120,7),(35,2),(160,9),(18,1),(128,7),(56,3),(96,5),(98,5),(20,1),(144,7),(21,1),(64,3),(112,5),(45,2),(160,7),(70,3),(24,1),(49,2),(224,9),(25,1),(128,5),(80,3),(27,1),(192,7),(28,1),(256,9),(144,5),(30,1),(63,2),(32,1),(98,3),(168,5),(35,1),(36,1),(256,7),(112,3),(192,5),(40,1),(42,1),(128,3),(224,5),(45,1),(48,1),(49,1),(50,1),(256,5),(160,3),(54,1),(56,1),(60,1),(63,1),(64,1),(70,1),(72,1),(224,3),(80,1),(84,1),(256,3),(96,1),(98,1),(112,1),(120,1),(128,1),(144,1),(160,1),(168,1),(192,1),(224,1),(256,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def goodGrowthGap8 (h : ℕ × ℕ) (z : ℕ × ℕ × ℕ) : Bool :=
  if (z.2.2 : ℤ) ≤ genericBoundLookup (128*h.1+h.2)+1 then true
  else let d := stripSmall8 (growthGap8 h z)
       decide ((0 < d ∧ d < 121) ∨ d.Prime ∨ d ∈ ExceptionModuli8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def goodGrowthGaps8 (h : ℕ × ℕ) : Bool := coeffWeights8.all (goodGrowthGap8 h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk0 : (((growthRatiosCert8.drop 0).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk1 : (((growthRatiosCert8.drop 8).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk2 : (((growthRatiosCert8.drop 16).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk3 : (((growthRatiosCert8.drop 24).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk4 : (((growthRatiosCert8.drop 32).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk5 : (((growthRatiosCert8.drop 40).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk6 : (((growthRatiosCert8.drop 48).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk7 : (((growthRatiosCert8.drop 56).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk8 : (((growthRatiosCert8.drop 64).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk9 : (((growthRatiosCert8.drop 72).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk10 : (((growthRatiosCert8.drop 80).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk11 : (((growthRatiosCert8.drop 88).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk12 : (((growthRatiosCert8.drop 96).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk13 : (((growthRatiosCert8.drop 104).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk14 : (((growthRatiosCert8.drop 112).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk15 : (((growthRatiosCert8.drop 120).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk16 : (((growthRatiosCert8.drop 128).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk17 : (((growthRatiosCert8.drop 136).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk18 : (((growthRatiosCert8.drop 144).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk19 : (((growthRatiosCert8.drop 152).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk20 : (((growthRatiosCert8.drop 160).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk21 : (((growthRatiosCert8.drop 168).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk22 : (((growthRatiosCert8.drop 176).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk23 : (((growthRatiosCert8.drop 184).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk24 : (((growthRatiosCert8.drop 192).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk25 : (((growthRatiosCert8.drop 200).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk26 : (((growthRatiosCert8.drop 208).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk27 : (((growthRatiosCert8.drop 216).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk28 : (((growthRatiosCert8.drop 224).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk29 : (((growthRatiosCert8.drop 232).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk30 : (((growthRatiosCert8.drop 240).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk31 : (((growthRatiosCert8.drop 248).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk32 : (((growthRatiosCert8.drop 256).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk33 : (((growthRatiosCert8.drop 264).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk34 : (((growthRatiosCert8.drop 272).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk35 : (((growthRatiosCert8.drop 280).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goodGrowthGap8Chk36 : (((growthRatiosCert8.drop 288).take 8).all goodGrowthGaps8) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allGrowthGaps8 : growthRatiosCert8.all goodGrowthGaps8 = true := by
  conv_lhs => rw [show growthRatiosCert8 = ((growthRatiosCert8.drop 0).take 8) ++ ((growthRatiosCert8.drop 8).take 8) ++ ((growthRatiosCert8.drop 16).take 8) ++ ((growthRatiosCert8.drop 24).take 8) ++ ((growthRatiosCert8.drop 32).take 8) ++ ((growthRatiosCert8.drop 40).take 8) ++ ((growthRatiosCert8.drop 48).take 8) ++ ((growthRatiosCert8.drop 56).take 8) ++ ((growthRatiosCert8.drop 64).take 8) ++ ((growthRatiosCert8.drop 72).take 8) ++ ((growthRatiosCert8.drop 80).take 8) ++ ((growthRatiosCert8.drop 88).take 8) ++ ((growthRatiosCert8.drop 96).take 8) ++ ((growthRatiosCert8.drop 104).take 8) ++ ((growthRatiosCert8.drop 112).take 8) ++ ((growthRatiosCert8.drop 120).take 8) ++ ((growthRatiosCert8.drop 128).take 8) ++ ((growthRatiosCert8.drop 136).take 8) ++ ((growthRatiosCert8.drop 144).take 8) ++ ((growthRatiosCert8.drop 152).take 8) ++ ((growthRatiosCert8.drop 160).take 8) ++ ((growthRatiosCert8.drop 168).take 8) ++ ((growthRatiosCert8.drop 176).take 8) ++ ((growthRatiosCert8.drop 184).take 8) ++ ((growthRatiosCert8.drop 192).take 8) ++ ((growthRatiosCert8.drop 200).take 8) ++ ((growthRatiosCert8.drop 208).take 8) ++ ((growthRatiosCert8.drop 216).take 8) ++ ((growthRatiosCert8.drop 224).take 8) ++ ((growthRatiosCert8.drop 232).take 8) ++ ((growthRatiosCert8.drop 240).take 8) ++ ((growthRatiosCert8.drop 248).take 8) ++ ((growthRatiosCert8.drop 256).take 8) ++ ((growthRatiosCert8.drop 264).take 8) ++ ((growthRatiosCert8.drop 272).take 8) ++ ((growthRatiosCert8.drop 280).take 8) ++ ((growthRatiosCert8.drop 288).take 8) from rfl]
  simp only [List.all_append,goodGrowthGap8Chk0,goodGrowthGap8Chk1,goodGrowthGap8Chk2,goodGrowthGap8Chk3,goodGrowthGap8Chk4,goodGrowthGap8Chk5,goodGrowthGap8Chk6,goodGrowthGap8Chk7,goodGrowthGap8Chk8,goodGrowthGap8Chk9,goodGrowthGap8Chk10,goodGrowthGap8Chk11,goodGrowthGap8Chk12,goodGrowthGap8Chk13,goodGrowthGap8Chk14,goodGrowthGap8Chk15,goodGrowthGap8Chk16,goodGrowthGap8Chk17,goodGrowthGap8Chk18,goodGrowthGap8Chk19,goodGrowthGap8Chk20,goodGrowthGap8Chk21,goodGrowthGap8Chk22,goodGrowthGap8Chk23,goodGrowthGap8Chk24,goodGrowthGap8Chk25,goodGrowthGap8Chk26,goodGrowthGap8Chk27,goodGrowthGap8Chk28,goodGrowthGap8Chk29,goodGrowthGap8Chk30,goodGrowthGap8Chk31,goodGrowthGap8Chk32,goodGrowthGap8Chk33,goodGrowthGap8Chk34,goodGrowthGap8Chk35,goodGrowthGap8Chk36,Bool.true_and]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem growthProhibitedResidual8 {h : ℕ × ℕ} {z : ℕ × ℕ × ℕ}
    (hh : h ∈ growthRatiosCert8) (hz : z ∈ coeffWeights8)
    (hw : ¬ (z.2.2 : ℤ) ≤ genericBoundLookup (128*h.1+h.2)+1) :
    let d := stripSmall8 (growthGap8 h z)
    (0 < d ∧ d < 121) ∨ d.Prime ∨ d ∈ ExceptionModuli8 := by
  have hgood := List.all_eq_true.mp (List.all_eq_true.mp allGrowthGaps8 h hh) z hz
  simp only [goodGrowthGap8, if_neg hw] at hgood
  exact of_decide_eq_true hgood
end SunN8

namespace SunN8
open OMA.MO316921

def posRatio8 (x y : ℕ) : ℕ × ℕ :=
  (max x y / Nat.gcd x y, min x y / Nat.gcd x y)
def absGap8 (a b : ℕ) : ℕ := (a - b) + (b - a)
theorem posRatioKey_eq8 (x y : ℕ) :
    posRatioKey x y = (posRatio8 x y).1 * 128 + (posRatio8 x y).2 := rfl

theorem gcd_dvd_max_min8 (x y : ℕ) :
    Nat.gcd x y ∣ max x y ∧ Nat.gcd x y ∣ min x y := by
  rcases le_total x y with h | h
  · simp only [max_eq_right h, min_eq_left h]
    exact ⟨Nat.gcd_dvd_right _ _, Nat.gcd_dvd_left _ _⟩
  · simp only [max_eq_left h, min_eq_right h]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

theorem cast_cross_div_gcd8 {m a b u v g : ℕ}
    (hg : g.Coprime m) (hga : g ∣ a) (hgb : g ∣ b) :
    ((a : ZMod m) * (v : ZMod m) = (b : ZMod m) * (u : ZMod m)) ↔
    ((((a/g : ℕ) : ZMod m) * (v : ZMod m)) =
        (((b/g : ℕ) : ZMod m) * (u : ZMod m))) := by
  let gu := ZMod.unitOfCoprime g hg
  have hv : (gu : ZMod m) = (g : ZMod m) := ZMod.coe_unitOfCoprime g hg
  have hu : IsUnit (g : ZMod m) := hv ▸ gu.isUnit
  have ha : (g : ZMod m) * ((a/g : ℕ) : ZMod m) = (a : ZMod m) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hga]
  have hb : (g : ZMod m) * ((b/g : ℕ) : ZMod m) = (b : ZMod m) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hgb]
  constructor
  · intro he
    apply hu.mul_left_cancel
    simpa only [← mul_assoc, ha, hb] using he
  · intro he
    simpa only [← mul_assoc, ha, hb] using
      congrArg (fun z : ZMod m => (g : ZMod m) * z) he

theorem cast_cross_div_coeff_gcd8 {m a b u v : ℕ} (hu : u.Coprime m) :
    ((a : ZMod m) * (v : ZMod m) = (b : ZMod m) * (u : ZMod m)) ↔
    ((a : ZMod m) * (((v/Nat.gcd u v : ℕ) : ZMod m)) =
      (b : ZMod m) * (((u/Nat.gcd u v : ℕ) : ZMod m))) := by
  have hg : (Nat.gcd u v).Coprime m :=
    ((hu.symm).coprime_dvd_right (Nat.gcd_dvd_left _ _)).symm
  have hh := cast_cross_div_gcd8 (m := m) (a := v) (b := u) (u := b) (v := a)
    hg (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  simpa only [mul_comm] using hh

theorem approxGap_dvd_of_cast_cross_eq8 {m a b u v : ℕ}
    (he : (a : ZMod m) * (v : ZMod m) = (b : ZMod m) * (u : ZMod m)) :
    m ∣ absGap8 (a*v) (b*u) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul] at he
  have h := (ZMod.natCast_eq_natCast_iff (a*v) (b*u) m).mp he
  exact Nat.dvd_add h.symm.dvd' h.dvd'

def reducedCoeffPair8 (i : DistinctPair (Fin 8)) : ℕ × ℕ :=
  let u := coeffNat8 i.val.2
  let v := coeffNat8 i.val.1
  (u / Nat.gcd u v, v / Nat.gcd u v)

theorem posRatio_gap_dvd_of_match8 {m x y : ℕ} (hm : m.Coprime 210)
    (hx : x.Coprime m) (hy : y.Coprime m)
    (i : DistinctPair (Fin 8))
    (h : coefUnits8 m hm i.val.2 / coefUnits8 m hm i.val.1 =
       castUnit (m := m) (max x y) / castUnit (min x y)) :
    m ∣ absGap8 ((posRatio8 x y).1 * (reducedCoeffPair8 i).2)
      ((posRatio8 x y).2 * (reducedCoeffPair8 i).1) := by
  have hx' : (max x y).Coprime m := by
    rcases le_total x y with h | h
    · simpa [max_eq_right h] using hy
    · simpa [max_eq_left h] using hx
  have hy' : (min x y).Coprime m := by
    rcases le_total x y with h | h
    · simpa [min_eq_left h] using hx
    · simpa [min_eq_right h] using hy
  have hxyg : (Nat.gcd x y).Coprime m := (hx.symm.coprime_dvd_right (Nat.gcd_dvd_left _ _)).symm
  have hp := div_eq_div_iff_mul_eq_mul.mp h
  have he := congrArg (fun (z : (ZMod m)ˣ) => (z : ZMod m)) hp
  simp only [Units.val_mul, coefUnits8, ZMod.coe_unitOfCoprime, castUnit_val hx', castUnit_val hy'] at he
  have hp1 := (cast_cross_div_gcd8 hxyg (gcd_dvd_max_min8 x y).1 (gcd_dvd_max_min8 x y).2).mp
    (show ((max x y : ℕ) : ZMod m) * (coeffNat8 i.val.1 : ZMod m) =
        ((min x y : ℕ) : ZMod m) * (coeffNat8 i.val.2 : ZMod m) from by
          simpa only [coeffNat8, mul_comm] using he.symm)
  have hp2 := (cast_cross_div_coeff_gcd8 (coefficientsCoprime_of_rough m hm i.val.2)).mp hp1
  exact approxGap_dvd_of_cast_cross_eq8 hp2

def reducedMultiplicity8 (r : ℕ × ℕ) : ℕ :=
  (Finset.univ.filter fun i : DistinctPair (Fin 8) =>
    coeffNat8 i.val.2 * r.2 = coeffNat8 i.val.1 * r.1).card

theorem nat_cross_div8 {a b u v g : ℕ} (hg : 0 < g) (hu : g ∣ u) (hv : g ∣ v) :
    a*v = b*u ↔ a*(v/g) = b*(u/g) := by
  have hL : g*(a*(v/g)) = a*v := by
    rw [show g*(a*(v/g)) = a*(g*(v/g)) by ac_rfl, Nat.mul_div_cancel' hv]
  have hR : g*(b*(u/g)) = b*u := by
    rw [show g*(b*(u/g)) = b*(g*(u/g)) by ac_rfl, Nat.mul_div_cancel' hu]
  exact Iff.trans (by rw [hL,hR]) (Nat.mul_left_cancel_iff hg)

theorem coeffWeight_eq_reducedMultiplicity8 (i : DistinctPair (Fin 8)) :
    rationalCoeffWeight8 (coeffRat8 i) = reducedMultiplicity8 (reducedCoeffPair8 i) := by
  unfold rationalCoeffWeight8 reducedMultiplicity8
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold coeffRat8 reducedCoeffPair8
  have hn (k : Fin 8) : (coeffNat8 k : ℚ) ≠ 0 := by
    exact ne_of_gt (by unfold coeffNat8; positivity)
  rw [div_eq_div_iff (hn _) (hn _)]
  have hN : ((coeffNat8 j.val.2 : ℚ) * (coeffNat8 i.val.1 : ℚ) =
      (coeffNat8 i.val.2 : ℚ) * (coeffNat8 j.val.1 : ℚ)) ↔
        coeffNat8 j.val.2 * coeffNat8 i.val.1 =
          coeffNat8 i.val.2 * coeffNat8 j.val.1 := by exact_mod_cast Iff.rfl
  rw [hN, Nat.mul_comm (coeffNat8 i.val.2) (coeffNat8 j.val.1)]
  exact nat_cross_div8 (Nat.gcd_pos_of_pos_left _ (by unfold coeffNat8; omega))
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem reducedCoeffPair8_mem (i : DistinctPair (Fin 8)) :
    reducedCoeffPair8 i ∈ coefficientRatios8 := by
  have h : ∀ i : DistinctPair (Fin 8), reducedCoeffPair8 i ∈ coefficientRatios8 := by
    decide +kernel
  exact h i

open SunN7.SupportGrowth
theorem signedPairBound_from_gapCap8 {m x y : ℕ} (hm : 121 ≤ m) (hc : m.Coprime 210)
    (hx : x.Coprime m) (hy : y.Coprime m) (cap : ℤ) (h0 : -1 ≤ cap)
    (hcap : ∀ z ∈ coefficientRatios8,
      m ∣ absGap8 ((posRatio8 x y).1*z.2) ((posRatio8 x y).2*z.1) →
        (reducedMultiplicity8 z : ℤ) - 1 ≤ cap) :
    signedBonus8 (coefUnits8 m hc) (castUnit x) (castUnit y) ≤ cap := by
  have hs : signedBonus8 (coefUnits8 m hc) (castUnit x) (castUnit y) =
      signedBonus8 (coefUnits8 m hc) (castUnit (max x y)) (castUnit (min x y)) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h,min_eq_left h,signedBonus8_symm]
    · rw [max_eq_left h,min_eq_right h]
  rw [hs]
  apply signedBonus_le_cap8 hm (coefUnits8 m hc) (fun i => ZMod.coe_unitOfCoprime _ _) _ _ cap h0
  intro i hi
  rw [coeffWeight_eq_reducedMultiplicity8]
  exact hcap _ (reducedCoeffPair8_mem i) (posRatio_gap_dvd_of_match8 hc hx hy i hi)

end SunN8

namespace SunN8
open SunN7.SupportGrowth
set_option maxHeartbeats 0 in
theorem coeffWeights_calibration8 : ∀ z ∈ coeffWeights8,
    reducedMultiplicity8 (z.1,z.2.1) = z.2.2 := by decide +kernel
theorem coeffWeights_projection8 :
    coeffWeights8.map (fun z => (z.1,z.2.1)) = coefficientRatios8 := rfl
theorem parent_lookup_ge8 : ∀ h ∈ parentRatiosCert8,
    -1 ≤ parentBoundLookup (128*h.1+h.2) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem growth_lookup_ge8 : ∀ h ∈ growthRatiosCert8,
    -1 ≤ genericBoundLookup (128*h.1+h.2) := by decide +kernel

theorem parentPairCap_of_cert8 {m x y : ℕ} (hm : 121 ≤ m) (hc : m.Coprime 210)
    (hp : ¬m.Prime) (hx : x.Coprime m) (hy : y.Coprime m)
    (hkey : posRatio8 x y ∈ parentRatiosCert8) :
    signedBonus8 (coefUnits8 m hc) (castUnit x) (castUnit y) ≤ parentPairBound x y := by
  unfold parentPairBound
  rw [posRatioKey_eq8]
  apply signedPairBound_from_gapCap8 hm hc hx hy _
    (by simpa only [Nat.mul_comm] using parent_lookup_ge8 _ hkey)
  intro z hz hd
  rw [← coeffWeights_projection8] at hz
  obtain ⟨c,hc',he⟩ := List.mem_map.mp hz
  subst z
  rw [coeffWeights_calibration8 _ hc']
  by_contra hn
  apply rough_not_dvd_if_strip_small_or_prime8 hm hc hp _ hd
  apply parentProhibitedResidual8 hkey hc'
  simpa only [Nat.mul_comm, sub_le_iff_le_add] using hn

theorem growthPairCap_of_cert8 {m x y : ℕ} (hm : 121 ≤ m) (hc : m.Coprime 210)
    (hp : ¬m.Prime) (hE : m ∉ ExceptionModuli8) (hx : x.Coprime m) (hy : y.Coprime m)
    (hkey : posRatio8 x y ∈ growthRatiosCert8) :
    signedBonus8 (coefUnits8 m hc) (castUnit x) (castUnit y) ≤ genericPairBound x y := by
  unfold genericPairBound
  rw [posRatioKey_eq8]
  apply signedPairBound_from_gapCap8 hm hc hx hy _
    (by simpa only [Nat.mul_comm] using growth_lookup_ge8 _ hkey)
  intro z hz hd
  rw [← coeffWeights_projection8] at hz
  obtain ⟨c,hc',he⟩ := List.mem_map.mp hz
  subst z
  rw [coeffWeights_calibration8 _ hc']
  by_contra hn
  apply generic_rough_not_dvd8 hm hc hp hE _ hd
  apply growthProhibitedResidual8 hkey hc'
  simpa only [Nat.mul_comm, sub_le_iff_le_add] using hn

end SunN8

namespace SunN8
open SunN7.SupportGrowth
theorem coefficientRatios8_cross :
    ∀ i j : Fin 8, i ≠ j →
      let a := i.val + 1
      let b := j.val + 1
      let q := (b / a.gcd b, a / a.gcd b)
      q ∈ coefficientRatios8 ∧ q.1 * a = q.2 * b := by
  decide +kernel

theorem growthRatioList_subset_coefficientRatios8 {m : ℕ} (hc : m.Coprime 210) :
    ∀ u ∈ growthRatioList (coefUnits8 m hc),
      u ∈ coefficientRatios8.map (fun q => castUnit q.1 / castUnit q.2) := by
  intro u hu
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hij,hju⟩ := List.mem_map.mp hi
  have hne : i ≠ j := by simpa using (List.mem_filter.mp hij).2
  let a := i.val + 1
  let b := j.val + 1
  let q := (b / a.gcd b, a / a.gcd b)
  obtain ⟨hq,hk⟩ := coefficientRatios8_cross i j hne
  change q ∈ coefficientRatios8 at hq
  change q.1 * a = q.2 * b at hk
  refine List.mem_map.mpr ⟨q,hq,?_⟩
  rw [← hju, div_eq_div_iff_mul_eq_mul]
  have hd : ∀ q ∈ coefficientRatios8, q.1 ∣ 210^3 ∧ q.2 ∣ 210^3 := by decide +kernel
  have h₁ := ((hc.pow_right 3).coprime_dvd_right (hd q hq).1).symm
  have h₂ := ((hc.pow_right 3).coprime_dvd_right (hd q hq).2).symm
  apply Units.ext
  simp only [Units.val_mul,castUnit_val h₁,castUnit_val h₂,coefUnits8,ZMod.coe_unitOfCoprime]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact congrArg (fun n : ℕ => (n : ZMod m)) (hk.trans (Nat.mul_comm ..))
end SunN8

namespace SunN8
open SunN7.SupportGrowth
def GenParentKeys8 : Prop :=
  ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r, ∀ y ∈ r,
    posRatio8 x y ∈ parentRatiosCert8
def GenGrowthKeys8 : Prop :=
  ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r, ∀ q ∈ coefficientRatios8,
    ∀ a ∈ buildRawGrowth r x q, ∀ b ∈ buildRawGrowth r x q,
      posRatio8 a b ∈ growthRatiosCert8
def GenGrowthCertified8 : Prop :=
  ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r, ∀ q ∈ coefficientRatios8,
    genericGrowthCandidate n (genericNatRows (n+1)) (buildRawGrowth r x q) = true

theorem genericDenseStages_of_certificates8
    (parent : GenParentKeys8) (growth : GenGrowthKeys8) (tested : GenGrowthCertified8) :
    ∀ m, 121 ≤ m → ∀ hc : m.Coprime 210, ¬m.Prime → m ∉ ExceptionModuli8 →
      DenseStagesVerified8 m (coefUnits8 m hc) (GenericStageTables8 m) := by
  intro m hm hc hp he
  have hqp : ∀ q ∈ coefficientRatios8, q.1 ∣ 210^3 ∧ q.2 ∣ 210^3 := by decide +kernel
  have hcapP : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r, ∀ y ∈ r,
      signedBonus8 (coefUnits8 m hc) (castUnit x) (castUnit y) ≤ parentPairBound x y := by
    intro n hn hn8 r hr x hx y hy
    have hco := genericNatRows_coprime hc (by omega) hr
    exact parentPairCap_of_cert8 hm hc hp (hco x hx) (hco y hy) (parent n hn hn8 r hr x hx y hy)
  have hcapG : ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r, ∀ q ∈ coefficientRatios8,
      ∀ a ∈ buildRawGrowth r x q, ∀ b ∈ buildRawGrowth r x q,
        signedBonus8 (coefUnits8 m hc) (castUnit a) (castUnit b) ≤ genericPairBound a b := by
    intro n hn hn8 r hr x hx q hq a ha b hb
    have hq1 := ((hc.pow_right 3).coprime_dvd_right (hqp q hq).1).symm
    have hq2 := ((hc.pow_right 3).coprime_dvd_right (hqp q hq).2).symm
    have hco := genericNatRows_coprime hc (by omega) hr
    have hall : ∀ y ∈ buildRawGrowth r x q, y.Coprime m := by
      intro y hy
      change y ∈ x*q.1 :: r.map (·*q.2) at hy
      rcases List.mem_cons.mp hy with h | h
      · exact h ▸ (hco x hx).mul_left hq1
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact (hco t ht).mul_left hq2
    exact growthPairCap_of_cert8 hm hc hp he (hall a ha) (hall b hb) (growth n hn hn8 r hr x hx q hq a ha b hb)
  exact ⟨genericStage_init8 m, genericUnitStage_cutoff8 hcapP,
    genericGrowth_stage_extensions hc hqp (growthRatioList_subset_coefficientRatios8 hc) tested hcapG,
    genericUnitStage_terminal8⟩

end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ratioScale8 (x y d : Nat) (hd : 0 < d) :
    posRatio8 (x*d) (y*d) = posRatio8 x y := by
  unfold posRatio8
  rw [Nat.gcd_mul_right, Nat.mul_min_mul_right, Nat.mul_max_mul_right,
      Nat.mul_div_mul_right _ _ hd, Nat.mul_div_mul_right _ _ hd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem newRatioScale8 (x y a b : Nat) (hx : 0 < x) :
    posRatio8 (x*a) (y*b) =
      posRatio8 ((x / Nat.gcd x y)*a) ((y / Nat.gcd x y)*b) := by
  let d := Nat.gcd x y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have hdx : (x/d)*d = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hdy : (y/d)*d = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  calc
    posRatio8 (x*a) (y*b) = posRatio8 (((x/d)*a)*d) (((y/d)*b)*d) := by
      rw [Nat.mul_right_comm (x/d), Nat.mul_right_comm (y/d), hdx, hdy]
    _ = _ := ratioScale8 _ _ _ hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem posRatio8_swap (x y : ℕ) : posRatio8 x y = posRatio8 y x := by
  unfold posRatio8
  rw [Nat.gcd_comm x y, max_comm x y, min_comm x y]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem posRatio8_self {x : ℕ} (hx : 0 < x) : posRatio8 x x = (1,1) := by
  simp [posRatio8, Nat.div_self hx]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def parentMemberCheck8 (r : List ℕ) : Bool :=
  r.all fun x => (decide (0 < x) && r.all fun y => parentRatiosCert8.contains (posRatio8 x y))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck1 : genericNatRows1.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck2 : genericNatRows2.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck3 : genericNatRows3.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck4 : genericNatRows4.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck5 : genericNatRows5.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck6 : genericNatRows6.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberCheck7 : genericNatRows7.all parentMemberCheck8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentMemberAll8 (n : ℕ) (h1 : 1 ≤ n) (h8 : n < 8) :
    (genericNatRows n).all parentMemberCheck8 = true := by
  interval_cases n <;> first | exact parentMemberCheck1 | exact parentMemberCheck2 | exact parentMemberCheck3 | exact parentMemberCheck4 | exact parentMemberCheck5 | exact parentMemberCheck6 | exact parentMemberCheck7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem genParentKeysVerified8 : GenParentKeys8 := by
  intro n h1 h8 r hr x hx y hy
  have h := List.all_eq_true.mp (List.all_eq_true.mp (parentMemberAll8 n h1 h8) r hr) x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem genericRowsPos8 {n : ℕ} {r : List ℕ} {x : ℕ} (h1 : 1 ≤ n) (h8 : n < 8)
    (hr : r ∈ genericNatRows n) (hx : x ∈ r) : 0 < x := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (parentMemberAll8 n h1 h8) r hr) x hx
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parentRatios_subset_growth8 : ∀ h ∈ parentRatiosCert8, h ∈ growthRatiosCert8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficientRatios_pos8 : ∀ q ∈ coefficientRatios8, 0 < q.1 ∧ 0 < q.2 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def nativeProductTest8 (h q : ℕ × ℕ) : Bool :=
  growthRatiosCert8.contains (posRatio8 (h.1*q.1) (h.2*q.2)) &&
  growthRatiosCert8.contains (posRatio8 (h.2*q.1) (h.1*q.2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def nativeProductAll8 (h : ℕ × ℕ) : Bool := coefficientRatios8.all (nativeProductTest8 h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_0 : (((parentRatiosCert8.drop 0).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_1 : (((parentRatiosCert8.drop 4).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_2 : (((parentRatiosCert8.drop 8).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_3 : (((parentRatiosCert8.drop 12).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_4 : (((parentRatiosCert8.drop 16).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_5 : (((parentRatiosCert8.drop 20).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_6 : (((parentRatiosCert8.drop 24).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_7 : (((parentRatiosCert8.drop 28).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_8 : (((parentRatiosCert8.drop 32).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductChk8_9 : (((parentRatiosCert8.drop 36).take 4).all nativeProductAll8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nativeProductCertified8 : parentRatiosCert8.all nativeProductAll8 = true := by
  conv_lhs => rw [show parentRatiosCert8 = ((parentRatiosCert8.drop 0).take 4) ++ ((parentRatiosCert8.drop 4).take 4) ++ ((parentRatiosCert8.drop 8).take 4) ++ ((parentRatiosCert8.drop 12).take 4) ++ ((parentRatiosCert8.drop 16).take 4) ++ ((parentRatiosCert8.drop 20).take 4) ++ ((parentRatiosCert8.drop 24).take 4) ++ ((parentRatiosCert8.drop 28).take 4) ++ ((parentRatiosCert8.drop 32).take 4) ++ ((parentRatiosCert8.drop 36).take 4) from rfl]
  simp only [List.all_append,nativeProductChk8_0,nativeProductChk8_1,nativeProductChk8_2,nativeProductChk8_3,nativeProductChk8_4,nativeProductChk8_5,nativeProductChk8_6,nativeProductChk8_7,nativeProductChk8_8,nativeProductChk8_9,Bool.true_and]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rawMixedPairKey8 {x y : ℕ} {q : ℕ × ℕ}
    (hx : 0 < x) (hxy : posRatio8 x y ∈ parentRatiosCert8) (hq : q ∈ coefficientRatios8) :
    posRatio8 (x*q.1) (y*q.2) ∈ growthRatiosCert8 := by
  have hc := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp nativeProductCertified8 _ hxy) q hq)
  rw [newRatioScale8 _ _ _ _ hx]
  rcases le_total x y with h | h
  · have hh : posRatio8 x y = (y / Nat.gcd x y, x / Nat.gcd x y) := by
      simp only [posRatio8, max_eq_right h, min_eq_left h]
    simpa only [hh] using (List.contains_iff_mem.mp hc.2)
  · have hh : posRatio8 x y = (x / Nat.gcd x y, y / Nat.gcd x y) := by
      simp only [posRatio8, max_eq_left h, min_eq_right h]
    simpa only [hh] using (List.contains_iff_mem.mp hc.1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem genGrowthKeysVerified8 : GenGrowthKeys8 := by
  intro n h1 h8 r hr x hx q hq a ha b hb
  have hxpos := genericRowsPos8 h1 h8 hr hx
  have hqpos := coefficientRatios_pos8 q hq
  change a ∈ x*q.1 :: r.map (·*q.2) at ha
  change b ∈ x*q.1 :: r.map (·*q.2) at hb
  rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
  · subst a
    subst b
    rw [posRatio8_self (Nat.mul_pos hxpos hqpos.1)]
    exact by decide +kernel
  · subst a
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact rawMixedPairKey8 hxpos (genParentKeysVerified8 n h1 h8 r hr x hx y hy) hq
  · subst b
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    rw [posRatio8_swap]
    exact rawMixedPairKey8 hxpos (genParentKeysVerified8 n h1 h8 r hr x hx y hy) hq
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    rw [ratioScale8 _ _ _ hqpos.2]
    exact parentRatios_subset_growth8 _ (genParentKeysVerified8 n h1 h8 r hr y hy z hz)
end SunN8

open SunN7.SupportGrowth
namespace SunN8
theorem posRatioKey_scaled (b x y : ℕ) (hb : 0 < b) :
    posRatioKey (x*b) (y*b) = posRatioKey x y := by
  unfold posRatioKey
  simp only [Nat.mul_comm x b,Nat.mul_comm y b,Nat.gcd_mul_left,Nat.mul_max_mul_left,
    Nat.mul_min_mul_left,Nat.mul_div_mul_left _ _ hb]

theorem pairScore_scaled (r : List ℕ) {b : ℕ} (hb : 0 < b) :
    pairScore genericPairBound (r.map (·*b)) = pairScore genericPairBound r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons,pairScore,List.map_map,ih]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    exact congrArg genericBoundLookup (posRatioKey_scaled b x y hb)

theorem scoreBuildFast8 (r : List ℕ) (x : ℕ) {q : ℕ × ℕ} (h : 0 < q.2) :
    pairScore genericPairBound (buildRawGrowth r x q) =
      (r.map fun y => genericPairBound (x*q.1) (y*q.2)).sum + pairScore genericPairBound r := by
  simp only [buildRawGrowth,pairScore,List.map_map,pairScore_scaled _ h]
  rfl

def genericGrowthFastCandidate (n : ℕ) (next : List (List ℕ)) (r : List ℕ)
    (score : ℤ) (x : ℕ) (q : ℕ × ℕ) : Bool :=
  if (r.map (·*q.2)).contains (x*q.1) then true else
  decide (((r.map fun y => genericPairBound (x*q.1) (y*q.2)).sum + score) < ((n+1).choose 2 : ℕ)) ||
    next.contains (primitiveGrowth (buildRawGrowth r x q))

def genericGrowthFastParent (n : ℕ) (next : List (List ℕ)) (r : List ℕ) : Bool :=
  let s := pairScore genericPairBound r
  r.all fun x => coefficientRatios8.all fun q => genericGrowthFastCandidate n next r s x q

theorem genericGrowthFastCandidate_eq {n x : ℕ} {next : List (List ℕ)} {r : List ℕ}
    {q : ℕ × ℕ} (hq : 0 < q.2) :
    genericGrowthFastCandidate n next r (pairScore genericPairBound r) x q =
      genericGrowthCandidate n next (buildRawGrowth r x q) := by
  unfold genericGrowthFastCandidate genericGrowthCandidate
  rw [scoreBuildFast8 r x hq]
  rfl

theorem genericGrowthFastParent_eq {n : ℕ} {next : List (List ℕ)} {r : List ℕ} :
    genericGrowthFastParent n next r = genericGrowthParent n next r := by
  have hcoeff : coefficientRatios8.all (fun q => decide (0 < q.2)) = true := by decide +kernel
  apply Bool.eq_iff_iff.mpr
  simp only [genericGrowthFastParent,genericGrowthParent,List.all_eq_true]
  constructor <;> intro hh x hx q hq
  · rw [← genericGrowthFastCandidate_eq (of_decide_eq_true (List.all_eq_true.mp hcoeff q hq))]
    exact hh x hx q hq
  · rw [genericGrowthFastCandidate_eq (of_decide_eq_true (List.all_eq_true.mp hcoeff q hq))]
    exact hh x hx q hq
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth1_0 : (((genericNatRows1.drop 0).take 3).all
    (genericGrowthFastParent 1 genericNatRows2)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth2_0 : (((genericNatRows2.drop 0).take 3).all
    (genericGrowthFastParent 2 genericNatRows3)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth2_1 : (((genericNatRows2.drop 3).take 3).all
    (genericGrowthFastParent 2 genericNatRows3)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_0 : (((genericNatRows3.drop 0).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_1 : (((genericNatRows3.drop 3).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_2 : (((genericNatRows3.drop 6).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_3 : (((genericNatRows3.drop 9).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_4 : (((genericNatRows3.drop 12).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_5 : (((genericNatRows3.drop 15).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_6 : (((genericNatRows3.drop 18).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_7 : (((genericNatRows3.drop 21).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_8 : (((genericNatRows3.drop 24).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth3_9 : (((genericNatRows3.drop 27).take 3).all
    (genericGrowthFastParent 3 genericNatRows4)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth7_0 : (((genericNatRows7.drop 0).take 3).all
    (genericGrowthFastParent 7 genericNatRows8)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth7_1 : (((genericNatRows7.drop 3).take 3).all
    (genericGrowthFastParent 7 genericNatRows8)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth7_2 : (((genericNatRows7.drop 6).take 3).all
    (genericGrowthFastParent 7 genericNatRows8)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth7_3 : (((genericNatRows7.drop 9).take 3).all
    (genericGrowthFastParent 7 genericNatRows8)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth7_4 : (((genericNatRows7.drop 12).take 3).all
    (genericGrowthFastParent 7 genericNatRows8)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth7_5 : (((genericNatRows7.drop 15).take 3).all
    (genericGrowthFastParent 7 genericNatRows8)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_0 : (((genericNatRows4.drop 0).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_1 : (((genericNatRows4.drop 3).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_2 : (((genericNatRows4.drop 6).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_3 : (((genericNatRows4.drop 9).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_4 : (((genericNatRows4.drop 12).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_5 : (((genericNatRows4.drop 15).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_6 : (((genericNatRows4.drop 18).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_7 : (((genericNatRows4.drop 21).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_8 : (((genericNatRows4.drop 24).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_9 : (((genericNatRows4.drop 27).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_10 : (((genericNatRows4.drop 30).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_11 : (((genericNatRows4.drop 33).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_12 : (((genericNatRows4.drop 36).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_13 : (((genericNatRows4.drop 39).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_14 : (((genericNatRows4.drop 42).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_15 : (((genericNatRows4.drop 45).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_16 : (((genericNatRows4.drop 48).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_17 : (((genericNatRows4.drop 51).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_18 : (((genericNatRows4.drop 54).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_19 : (((genericNatRows4.drop 57).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth4_20 : (((genericNatRows4.drop 60).take 3).all
    (genericGrowthFastParent 4 genericNatRows5)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_0 : (((genericNatRows5.drop 0).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_1 : (((genericNatRows5.drop 3).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_2 : (((genericNatRows5.drop 6).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_3 : (((genericNatRows5.drop 9).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_4 : (((genericNatRows5.drop 12).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_5 : (((genericNatRows5.drop 15).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_6 : (((genericNatRows5.drop 18).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_7 : (((genericNatRows5.drop 21).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_8 : (((genericNatRows5.drop 24).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_9 : (((genericNatRows5.drop 27).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_10 : (((genericNatRows5.drop 30).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_11 : (((genericNatRows5.drop 33).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_12 : (((genericNatRows5.drop 36).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_13 : (((genericNatRows5.drop 39).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_14 : (((genericNatRows5.drop 42).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_15 : (((genericNatRows5.drop 45).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_16 : (((genericNatRows5.drop 48).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_17 : (((genericNatRows5.drop 51).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_18 : (((genericNatRows5.drop 54).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_19 : (((genericNatRows5.drop 57).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_20 : (((genericNatRows5.drop 60).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_21 : (((genericNatRows5.drop 63).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_22 : (((genericNatRows5.drop 66).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_23 : (((genericNatRows5.drop 69).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_24 : (((genericNatRows5.drop 72).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth5_25 : (((genericNatRows5.drop 75).take 3).all
    (genericGrowthFastParent 5 genericNatRows6)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_0 : (((genericNatRows6.drop 0).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_1 : (((genericNatRows6.drop 3).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_2 : (((genericNatRows6.drop 6).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_3 : (((genericNatRows6.drop 9).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_4 : (((genericNatRows6.drop 12).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_5 : (((genericNatRows6.drop 15).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_6 : (((genericNatRows6.drop 18).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_7 : (((genericNatRows6.drop 21).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_8 : (((genericNatRows6.drop 24).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_9 : (((genericNatRows6.drop 27).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_10 : (((genericNatRows6.drop 30).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_11 : (((genericNatRows6.drop 33).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_12 : (((genericNatRows6.drop 36).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_13 : (((genericNatRows6.drop 39).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_14 : (((genericNatRows6.drop 42).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_15 : (((genericNatRows6.drop 45).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_16 : (((genericNatRows6.drop 48).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedFastGrowth6_17 : (((genericNatRows6.drop 51).take 3).all
    (genericGrowthFastParent 6 genericNatRows7)) = true := by decide +kernel
end SunN8

namespace SunN8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def BlocksOk {α : Type} (f : α → Bool) : List (List α) → Prop
| [] => True
| r :: rs => r.all f = true ∧ BlocksOk f rs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BlocksOk.all {α : Type} (f : α → Bool) (rs : List (List α)) (h : BlocksOk f rs) :
    rs.flatten.all f = true := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨ha, ht⟩ := h
    exact List.all_append.trans (congrArg₂ Bool.and ha (ih ht))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk1 : (genericNatRows1.all (genericGrowthParent 1 genericNatRows2)) = true := by
  let f := genericGrowthFastParent 1 genericNatRows2
  let rs : List (List (List Nat)) := [(genericNatRows1.drop 0).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth1_0, trivial⟩
  have hf : genericGrowthParent 1 genericNatRows2 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 1) (next := genericNatRows2) (r := r)).symm
  have hr : genericNatRows1 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows1.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk2 : (genericNatRows2.all (genericGrowthParent 2 genericNatRows3)) = true := by
  let f := genericGrowthFastParent 2 genericNatRows3
  let rs : List (List (List Nat)) := [(genericNatRows2.drop 0).take 3, (genericNatRows2.drop 3).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth2_0, checkedFastGrowth2_1, trivial⟩
  have hf : genericGrowthParent 2 genericNatRows3 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 2) (next := genericNatRows3) (r := r)).symm
  have hr : genericNatRows2 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows2.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk3 : (genericNatRows3.all (genericGrowthParent 3 genericNatRows4)) = true := by
  let f := genericGrowthFastParent 3 genericNatRows4
  let rs : List (List (List Nat)) := [(genericNatRows3.drop 0).take 3, (genericNatRows3.drop 3).take 3, (genericNatRows3.drop 6).take 3, (genericNatRows3.drop 9).take 3, (genericNatRows3.drop 12).take 3, (genericNatRows3.drop 15).take 3, (genericNatRows3.drop 18).take 3, (genericNatRows3.drop 21).take 3, (genericNatRows3.drop 24).take 3, (genericNatRows3.drop 27).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth3_0, checkedFastGrowth3_1, checkedFastGrowth3_2, checkedFastGrowth3_3, checkedFastGrowth3_4, checkedFastGrowth3_5, checkedFastGrowth3_6, checkedFastGrowth3_7, checkedFastGrowth3_8, checkedFastGrowth3_9, trivial⟩
  have hf : genericGrowthParent 3 genericNatRows4 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 3) (next := genericNatRows4) (r := r)).symm
  have hr : genericNatRows3 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows3.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk4 : (genericNatRows4.all (genericGrowthParent 4 genericNatRows5)) = true := by
  let f := genericGrowthFastParent 4 genericNatRows5
  let rs : List (List (List Nat)) := [(genericNatRows4.drop 0).take 3, (genericNatRows4.drop 3).take 3, (genericNatRows4.drop 6).take 3, (genericNatRows4.drop 9).take 3, (genericNatRows4.drop 12).take 3, (genericNatRows4.drop 15).take 3, (genericNatRows4.drop 18).take 3, (genericNatRows4.drop 21).take 3, (genericNatRows4.drop 24).take 3, (genericNatRows4.drop 27).take 3, (genericNatRows4.drop 30).take 3, (genericNatRows4.drop 33).take 3, (genericNatRows4.drop 36).take 3, (genericNatRows4.drop 39).take 3, (genericNatRows4.drop 42).take 3, (genericNatRows4.drop 45).take 3, (genericNatRows4.drop 48).take 3, (genericNatRows4.drop 51).take 3, (genericNatRows4.drop 54).take 3, (genericNatRows4.drop 57).take 3, (genericNatRows4.drop 60).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth4_0, checkedFastGrowth4_1, checkedFastGrowth4_2, checkedFastGrowth4_3, checkedFastGrowth4_4, checkedFastGrowth4_5, checkedFastGrowth4_6, checkedFastGrowth4_7, checkedFastGrowth4_8, checkedFastGrowth4_9, checkedFastGrowth4_10, checkedFastGrowth4_11, checkedFastGrowth4_12, checkedFastGrowth4_13, checkedFastGrowth4_14, checkedFastGrowth4_15, checkedFastGrowth4_16, checkedFastGrowth4_17, checkedFastGrowth4_18, checkedFastGrowth4_19, checkedFastGrowth4_20, trivial⟩
  have hf : genericGrowthParent 4 genericNatRows5 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 4) (next := genericNatRows5) (r := r)).symm
  have hr : genericNatRows4 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows4.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk5 : (genericNatRows5.all (genericGrowthParent 5 genericNatRows6)) = true := by
  let f := genericGrowthFastParent 5 genericNatRows6
  let rs : List (List (List Nat)) := [(genericNatRows5.drop 0).take 3, (genericNatRows5.drop 3).take 3, (genericNatRows5.drop 6).take 3, (genericNatRows5.drop 9).take 3, (genericNatRows5.drop 12).take 3, (genericNatRows5.drop 15).take 3, (genericNatRows5.drop 18).take 3, (genericNatRows5.drop 21).take 3, (genericNatRows5.drop 24).take 3, (genericNatRows5.drop 27).take 3, (genericNatRows5.drop 30).take 3, (genericNatRows5.drop 33).take 3, (genericNatRows5.drop 36).take 3, (genericNatRows5.drop 39).take 3, (genericNatRows5.drop 42).take 3, (genericNatRows5.drop 45).take 3, (genericNatRows5.drop 48).take 3, (genericNatRows5.drop 51).take 3, (genericNatRows5.drop 54).take 3, (genericNatRows5.drop 57).take 3, (genericNatRows5.drop 60).take 3, (genericNatRows5.drop 63).take 3, (genericNatRows5.drop 66).take 3, (genericNatRows5.drop 69).take 3, (genericNatRows5.drop 72).take 3, (genericNatRows5.drop 75).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth5_0, checkedFastGrowth5_1, checkedFastGrowth5_2, checkedFastGrowth5_3, checkedFastGrowth5_4, checkedFastGrowth5_5, checkedFastGrowth5_6, checkedFastGrowth5_7, checkedFastGrowth5_8, checkedFastGrowth5_9, checkedFastGrowth5_10, checkedFastGrowth5_11, checkedFastGrowth5_12, checkedFastGrowth5_13, checkedFastGrowth5_14, checkedFastGrowth5_15, checkedFastGrowth5_16, checkedFastGrowth5_17, checkedFastGrowth5_18, checkedFastGrowth5_19, checkedFastGrowth5_20, checkedFastGrowth5_21, checkedFastGrowth5_22, checkedFastGrowth5_23, checkedFastGrowth5_24, checkedFastGrowth5_25, trivial⟩
  have hf : genericGrowthParent 5 genericNatRows6 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 5) (next := genericNatRows6) (r := r)).symm
  have hr : genericNatRows5 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows5.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk6 : (genericNatRows6.all (genericGrowthParent 6 genericNatRows7)) = true := by
  let f := genericGrowthFastParent 6 genericNatRows7
  let rs : List (List (List Nat)) := [(genericNatRows6.drop 0).take 3, (genericNatRows6.drop 3).take 3, (genericNatRows6.drop 6).take 3, (genericNatRows6.drop 9).take 3, (genericNatRows6.drop 12).take 3, (genericNatRows6.drop 15).take 3, (genericNatRows6.drop 18).take 3, (genericNatRows6.drop 21).take 3, (genericNatRows6.drop 24).take 3, (genericNatRows6.drop 27).take 3, (genericNatRows6.drop 30).take 3, (genericNatRows6.drop 33).take 3, (genericNatRows6.drop 36).take 3, (genericNatRows6.drop 39).take 3, (genericNatRows6.drop 42).take 3, (genericNatRows6.drop 45).take 3, (genericNatRows6.drop 48).take 3, (genericNatRows6.drop 51).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth6_0, checkedFastGrowth6_1, checkedFastGrowth6_2, checkedFastGrowth6_3, checkedFastGrowth6_4, checkedFastGrowth6_5, checkedFastGrowth6_6, checkedFastGrowth6_7, checkedFastGrowth6_8, checkedFastGrowth6_9, checkedFastGrowth6_10, checkedFastGrowth6_11, checkedFastGrowth6_12, checkedFastGrowth6_13, checkedFastGrowth6_14, checkedFastGrowth6_15, checkedFastGrowth6_16, checkedFastGrowth6_17, trivial⟩
  have hf : genericGrowthParent 6 genericNatRows7 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 6) (next := genericNatRows7) (r := r)).symm
  have hr : genericNatRows6 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows6.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGrowthChk7 : (genericNatRows7.all (genericGrowthParent 7 genericNatRows8)) = true := by
  let f := genericGrowthFastParent 7 genericNatRows8
  let rs : List (List (List Nat)) := [(genericNatRows7.drop 0).take 3, (genericNatRows7.drop 3).take 3, (genericNatRows7.drop 6).take 3, (genericNatRows7.drop 9).take 3, (genericNatRows7.drop 12).take 3, (genericNatRows7.drop 15).take 3]
  have hchecks : BlocksOk f rs := ⟨checkedFastGrowth7_0, checkedFastGrowth7_1, checkedFastGrowth7_2, checkedFastGrowth7_3, checkedFastGrowth7_4, checkedFastGrowth7_5, trivial⟩
  have hf : genericGrowthParent 7 genericNatRows8 = f := funext fun r =>
    (genericGrowthFastParent_eq (n := 7) (next := genericNatRows8) (r := r)).symm
  have hr : genericNatRows7 = rs.flatten := rfl
  exact (congrArg (fun g => genericNatRows7.all g) hf).trans ((congrArg (fun t => t.all f) hr).trans (BlocksOk.all f rs hchecks))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem genericGrowthCheckAll :
    ∀ n, 1 ≤ n → n < 8 → ∀ r ∈ genericNatRows n, ∀ x ∈ r,
    ∀ q ∈ coefficientRatios8,
    genericGrowthCandidate n (genericNatRows (n+1)) (buildRawGrowth r x q) = true := by
  intro n h1 h8 r hr x hx q hq
  have hh : ((genericNatRows n).all (genericGrowthParent n (genericNatRows (n+1)))) = true := by
    interval_cases n
    · exact allGrowthChk1
    · exact allGrowthChk2
    · exact allGrowthChk3
    · exact allGrowthChk4
    · exact allGrowthChk5
    · exact allGrowthChk6
    · exact allGrowthChk7
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hh r hr) x hx) q hq
end SunN8

open OMA.MO316921 SunN8 SunN7.SupportGrowth
namespace N8ModularReplay

def field8 (packed k : ℕ) : ℕ := (packed >>> (8*k)) &&& 255
def field16 (packed k : ℕ) : ℕ := (packed >>> (16*k)) &&& 65535
def scorePair (m inv w a b : ℕ) : ℤ := (field8 w (a * field8 inv b % m) : ℤ) - 1
def scoreRow (m inv w : ℕ) (r : List ℕ) : ℤ := pairScore (scorePair m inv w) r
def acceptedFastRow (m n inv w : ℕ) (nxt : List (List ℕ)) (r : List ℕ)
    (parent threshold plan : ℕ) : Bool :=
  decide (scoreRow m inv w r = (parent : ℤ) - (r.length.choose 2 : ℕ)) &&
  decide (((n+1).choose 2 : ℕ) + r.length + r.length.choose 2 = threshold + parent) &&
  decide (0 < threshold) &&
  let inverses := r.map (field8 inv)
  (List.range m).all (fun j =>
    if r.contains j then true else
    let c := field16 plan j
    if c = 0 then decide (((inverses.map fun q => field8 w (j*q%m)).sum) < threshold) else
      let scale := (c-1)%256+1
      let i := (c-1)/256
      decide (scale.Coprime m) &&
        (nxt[i]? == some (((j::r).map fun x => x*scale % m).insertionSort (· ≤ ·))))

theorem gain_exact (m inv w j : ℕ) (r : List ℕ) :
    (r.map (scorePair m inv w j)).sum =
      (↑(((r.map (field8 inv)).map fun q => field8 w (j*q%m)).sum) : ℤ) - (r.length : ℤ) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih,scorePair]
    omega

theorem acceptedFastRow_sound {m n inv w : ℕ} {nxt : List (List ℕ)} {r : List ℕ}
    {parent threshold plan : ℕ} (h : acceptedFastRow m n inv w nxt r parent threshold plan = true) :
    (scoreRow m inv w r - (r.length : ℤ) < ((n+1).choose 2 : ℕ)) ∧
    (∀ j < m, j ∉ r →
      (((n+1).choose 2 : ℕ) : ℤ) ≤ scoreRow m inv w (j::r) →
      ∃ k, k.Coprime m ∧ ∃ t ∈ nxt,
        ((j::r).map fun x => x*k % m).Perm t) := by
  unfold acceptedFastRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hth⟩,hh⟩,ha⟩ := h
  refine ⟨by omega, ?_⟩
  intro j hj hn hd
  have hz := List.all_eq_true.mp ha j (List.mem_range.mpr hj)
  have hd' : (r.map (scorePair m inv w j)).sum + scoreRow m inv w r ≥ ((n+1).choose 2 : ℕ) := hd
  rw [gain_exact] at hd'
  rw [if_neg (by simpa using hn)] at hz
  split at hz
  · have hsmall := of_decide_eq_true hz
    omega
  · obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp hz
    have he' := beq_iff_eq.mp he
    refine ⟨_,of_decide_eq_true hc,_,List.mem_of_getElem? he',?_⟩
    exact List.perm_insertionSort (fun a b : ℕ => a ≤ b) _ |>.symm

end N8ModularReplay

open OMA.MO316921 SunN8 SunN7.SupportGrowth
namespace N8ModularReplay

def residue8 {m : ℕ} (a : (ZMod m)ˣ) := (a : ZMod m).val
theorem residue8_injective (m : ℕ) [NeZero m] : Function.Injective (residue8 (m := m)) :=
  (ZMod.val_injective m).comp Units.val_injective
theorem residue8_coprime {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) : (residue8 a).Coprime m := by
  apply (ZMod.isUnit_iff_coprime (residue8 a) m).1
  simpa [residue8] using a.isUnit
theorem residue8_lt {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) : residue8 a < m := ZMod.val_lt _

theorem residue8_div {m inv : ℕ} [NeZero m] (hm : 1 < m)
    (hInv : ∀ x : Fin m, x.val.Coprime m → (x.val * field8 inv x.val) % m = 1)
    (a b : (ZMod m)ˣ) : residue8 (a/b) = (residue8 a * field8 inv (residue8 b)) % m := by
  have hd := hInv ⟨residue8 b, residue8_lt b⟩ (residue8_coprime b)
  have hcast : (b : ZMod m) * (field8 inv (residue8 b) : ZMod m) = 1 := by
    have e := (ZMod.natCast_eq_natCast_iff' (residue8 b * field8 inv (residue8 b)) 1 m).2
      (by simpa [Nat.mod_eq_of_lt hm] using hd)
    simpa [Nat.cast_mul, residue8] using e
  have invEq : ((b⁻¹ : (ZMod m)ˣ) : ZMod m) = (field8 inv (residue8 b) : ZMod m) := by
    apply b.mul_right_inj.mp
    rw [hcast, Units.mul_inv]
  unfold residue8
  rw [div_eq_mul_inv, Units.val_mul, invEq, ← ZMod.natCast_zmod_val (a : ZMod m),
    ← Nat.cast_mul, ZMod.val_natCast]
  simp only [residue8, ZMod.natCast_zmod_val]

theorem residue8_coeff {m : ℕ} [NeZero m] (hm : 8 < m)
    (hc : m.Coprime 210) (i : Fin 8) :
    residue8 (coefUnits8 m hc i) = i.val+1 := by
  rw [residue8, coefUnits8, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have := i.isLt; omega)]

def InverseCheck (m inv : ℕ) : Prop :=
  ∀ x : Fin m, x.val.Coprime m → (x.val * field8 inv x.val) % m = 1
def WeightCheck (m inv w : ℕ) : Prop :=
  ∀ q : Fin m, field8 w q.val =
    (Finset.univ.filter fun v : DistinctPair (Fin 8) =>
      (v.val.2.val+1) * field8 inv (v.val.1.val+1) % m = q.val).card

theorem ratioWeight_calibration {m inv w : ℕ} [NeZero m] (hm : 8 < m)
    (hc : m.Coprime 210) (hInv : InverseCheck m inv) (hWeight : WeightCheck m inv w)
    (q : (ZMod m)ˣ) : field8 w (residue8 q) = unitRatioWeight (coefUnits8 m hc) q := by
  rw [hWeight ⟨residue8 q, residue8_lt q⟩]
  unfold unitRatioWeight
  congr 1
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← (residue8_injective m).eq_iff, residue8_div (by omega : 1 < m) hInv,
    residue8_coeff hm, residue8_coeff hm]

theorem scorePair_calibration {m inv w : ℕ} [NeZero m] (hm : 8 < m)
    (hc : m.Coprime 210) (hInv : InverseCheck m inv) (hWeight : WeightCheck m inv w)
    (a b : (ZMod m)ˣ) :
    scorePair m inv w (residue8 a) (residue8 b) = signedBonus8 (coefUnits8 m hc) a b := by
  unfold scorePair signedBonus8
  rw [← residue8_div (by omega : 1 < m) hInv,ratioWeight_calibration hm hc hInv hWeight,
    signedWeight_eq_unitRatioWeight8]

theorem scoreRow_calibration {m inv w : ℕ} [NeZero m] (hm : 8 < m)
    (hc : m.Coprime 210) (hInv : InverseCheck m inv) (hWeight : WeightCheck m inv w)
    (r : List (ZMod m)ˣ) :
    scoreRow m inv w (r.map residue8) = pairScore (signedBonus8 (coefUnits8 m hc)) r := by
  rw [scoreRow,← pairScore_map_general]
  simp only [scorePair_calibration hm hc hInv hWeight]

theorem residue8_decode_of_unit {m : ℕ} [NeZero m] {a : ℕ} (h : a.Coprime m) (ha : a < m) :
    residue8 (castUnit (m := m) a) = a := by
  rw [residue8,castUnit_val h,ZMod.val_natCast,Nat.mod_eq_of_lt ha]

theorem decode_mul_mod {m a : ℕ} [NeZero m] (ha : a.Coprime m) (x : (ZMod m)ˣ) :
    castUnit (m := m) (residue8 x * a % m) = ZMod.unitOfCoprime a ha * x := by
  have hc : (residue8 x * a % m).Coprime m := by
    rw [ZMod.coprime_mod_iff_coprime, Nat.coprime_mul_iff_left]
    exact ⟨residue8_coprime x, ha⟩
  apply Units.ext
  rw [castUnit_val hc, ZMod.natCast_mod, Nat.cast_mul, Units.val_mul, mul_comm]
  simp [residue8]

theorem residue_roundtrip {m : ℕ} [NeZero m] (r : List ℕ)
    (hr : ∀ x ∈ r, x.Coprime m ∧ x < m) :
    (r.map (castUnit (m := m))).map residue8 = r := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id r]
  apply List.map_congr_left
  intro x hx
  exact residue8_decode_of_unit (hr x hx).1 (hr x hx).2

end N8ModularReplay

open SunN8 SunN7.SupportGrowth
namespace N8ModularReplay

def planPack (s : List (ℕ × ℕ)) : ℕ := s.foldl (fun acc w => acc + (w.2 <<< (16*w.1))) 0

def fastCheckPlan (m n inv w : ℕ) (nxt : List (List ℕ))
    (row : List ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  acceptedFastRow m n inv w nxt row.1 row.2.1 row.2.2.1 (planPack row.2.2.2)

def checkSpecialTerminal (m : ℕ) (row : List ℕ × ℕ × ℕ) : Bool :=
  decide (row.2.2.Coprime m) &&
  (genericNatRows8[row.2.1]? == some (((row.1.map fun x => x*row.2.2 % m)).insertionSort (· ≤ ·)))
def checkSpecialMembers (m : ℕ) (r : List ℕ) : Bool :=
  r.all fun a => decide (a.Coprime m ∧ a < m)

def NumericSpecialCertificate (m inv w : ℕ) (rows : ℕ → List (List ℕ)) : Prop :=
  [1] ∈ rows 1 ∧
  (∀ n, 1 ≤ n → n ≤ 8 → ∀ r ∈ rows n, checkSpecialMembers m r = true) ∧
  (∀ n, 1 ≤ n → n < 8 → ∀ r ∈ rows n, ∃ p t s, fastCheckPlan m n inv w (rows (n+1)) (r,p,t,s) = true) ∧
  (∀ r ∈ rows 8, ∃ i k, checkSpecialTerminal m (r,i,k) = true)

theorem scaled_residue_map8 {m k : ℕ} [NeZero m] (hk : k.Coprime m)
    (r : List (ZMod m)ˣ) :
    (((r.map residue8).map fun x => x*k % m).map castUnit) =
      r.map (ZMod.unitOfCoprime k hk * ·) := by
  simp only [List.map_map, Function.comp_def, decode_mul_mod hk]

theorem specialNumericStageSound {m inv w : ℕ} {rows : ℕ → List (List ℕ)}
    (hm : 8 < m) (hc : m.Coprime 210) (hInv : InverseCheck m inv) (hWeight : WeightCheck m inv w)
    (hcert : NumericSpecialCertificate m inv w rows) :
    DenseStagesVerified8 m (coefUnits8 m hc) (fun n => (rows n).map (List.map castUnit)) := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨hinit,hmem,hsteps,hlast⟩ := hcert
  have hall (n : ℕ) (hn : 1 ≤ n) (hn8 : n ≤ 8) (r : List ℕ) (hr : r ∈ rows n) :
      (r.map (castUnit (m := m))).map residue8 = r := by
    apply residue_roundtrip
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (hmem n hn hn8 r hr) a ha)
  have hcast : (castUnit (m := m) 1) = 1 := by
    apply Units.ext
    simpa using castUnit_val (Nat.coprime_one_left m)
  refine ⟨List.mem_map.mpr ⟨[1],hinit,by simp [hcast]⟩,?_,?_,?_⟩
  · intro n hn hn8 R hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    obtain ⟨p,t,s,hs⟩ := hsteps n hn hn8 r hr
    have hk := (acceptedFastRow_sound hs).1
    rw [List.length_map]
    rw [← scoreRow_calibration hm hc hInv hWeight, hall n hn (by omega) r hr]
    exact hk
  · intro n hn hn8 R hR j hj _ hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    obtain ⟨p,t,s,hs⟩ := hsteps n hn hn8 r hr
    have he := hall n hn (by omega) r hr
    have hnj : residue8 j ∉ r := by
      intro h
      rw [← he] at h
      obtain ⟨u,hu,hu'⟩ := List.mem_map.mp h
      exact hj ((residue8_injective m hu') ▸ hu)
    rw [← scoreRow_calibration hm hc hInv hWeight, List.map_cons, he] at hd
    obtain ⟨k,hk,b,hb,hperm⟩ := (acceptedFastRow_sound hs).2 _ (residue8_lt j) hnj hd
    refine ⟨ZMod.unitOfCoprime k hk, b.map castUnit, List.mem_map.mpr ⟨b,hb,rfl⟩, ?_⟩
    have hp := hperm.map (castUnit (m := m))
    have hrw := scaled_residue_map8 hk (j :: r.map (castUnit (m := m)))
    rw [List.map_cons, he] at hrw
    rw [← hrw]
    exact hp
  · intro R hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    obtain ⟨i,k,h⟩ := hlast r hr
    unfold checkSpecialTerminal at h
    obtain ⟨hc',he⟩ := Bool.and_eq_true_iff.mp h
    have hk := of_decide_eq_true hc'
    let target := ((r.map fun x => x*k % m)).insertionSort (· ≤ ·)
    have ht : target ∈ genericNatRows8 := List.mem_of_getElem? (beq_iff_eq.mp he)
    refine ⟨ZMod.unitOfCoprime k hk,target.map castUnit,List.mem_map.mpr ⟨target,ht,rfl⟩,?_⟩
    have he' := hall 8 (by decide) (by decide) r hr
    have hperm := (List.perm_insertionSort (· ≤ ·) (r.map fun x => x*k % m)).symm.map (castUnit (m := m))
    have hrw := scaled_residue_map8 hk (r.map (castUnit (m := m)))
    rw [he'] at hrw
    rw [← hrw]
    exact hperm

end N8ModularReplay

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse121 : ℕ := 1171727704887670914643297401514993714907156826470537805240571504326117398027581646798680888845529363294152749265877870948357845822527804457557842931913560837856215815147666846777931310057762154739964006593740075343492136216580982843233198017423776879774976750068679294458607836567175306215680
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights121 : ℕ := 1876907846543795538124168485390158105740685945310036562838232948182098914690368100419493186082787058236860524908337889353034882220745003692568377736686050681346181738704408232400386111691056229578259972942786782713494201574480409350424735674355868512813056
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(31,769),(41,1025),(61,2),(62,1065),(81,259),(82,799),(91,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(16,1537),(25,1793),(31,2049),(32,2305),(41,2561),(42,2817),(43,3073),(50,3329),(53,3585),(61,258),(62,3841),(63,4097),(64,4353),(70,4609),(73,4865),(81,5121),(82,5377),(83,5633),(87,5889),(91,6145),(92,6401),(98,6657),(104,6913),(106,7169)]),([1,3],2,4,[(2,1),(4,7425),(6,5201),(31,7681),(61,770),(62,2601)]),([1,4],2,4,[(2,257),(3,7425),(8,6235),(61,1282),(82,7711)]),([1,31],2,4,[(2,2049),(3,7681),(61,3842),(62,5458),(76,3115),(91,7428)]),([1,41],2,4,[(2,2561),(61,5378),(81,3),(82,3902)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(31,769),(41,1025),(61,1281),(62,1537),(82,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1341),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(19,3841),(25,4097),(31,4353),(32,4609),(41,4865),(42,5121),(43,5377),(45,5633),(50,5889),(53,6145),(61,2562),(62,6401),(63,6657),(64,6913),(70,7169),(73,7425),(75,7681),(81,7937),(82,8193),(83,8449),(84,8705),(86,8961),(87,9217),(91,9473),(92,9729),(98,9985),(100,10241),(104,10497),(106,10753)]),([1,2,5],6,6,[(4,2049),(61,2818),(63,11009)]),([1,2,6],7,5,[(3,257),(4,1341),(8,11265),(12,11521),(61,3074),(62,11777)]),([1,2,7],6,6,[(4,2305),(61,3330),(64,12033)]),([1,2,8],7,5,[(3,513),(4,2561),(6,11265),(16,12289),(43,12545),(61,3586),(82,12801)]),([1,2,16],6,6,[(4,3585),(8,12289),(32,13057),(61,4610)]),([1,2,25],6,6,[(4,4097),(50,13313),(61,5890),(73,11071)]),([1,2,31],7,5,[(3,769),(4,4353),(61,6402),(62,13569),(76,13825),(91,14081)]),([1,2,32],6,6,[(4,4609),(16,13057),(61,6914),(64,14337)]),([1,2,41],8,4,[(3,1025),(4,4865),(43,14593),(61,8194),(62,14849),(81,259),(82,1598),(91,15105)]),([1,2,42],6,6,[(4,5121),(61,8706)]),([1,2,43],7,5,[(4,5377),(8,12545),(41,14593),(61,8962),(82,13599),(86,13900)]),([1,2,50],6,6,[(4,5889),(25,13313),(61,10242)]),([1,2,53],6,6,[(4,6145),(61,10754),(87,14368),(106,13072)]),([1,2,62],8,4,[(3,1537),(4,6401),(6,11777),(31,13569),(41,14849),(61,2),(82,15361),(91,15617)]),([1,2,63],6,6,[(4,6657),(5,11009),(61,2050),(92,13337)]),([1,2,64],6,6,[(4,6913),(7,12033),(32,14337),(61,2306)]),([1,2,70],6,6,[(4,7169),(61,3842)]),([1,2,73],6,6,[(4,7425),(25,11071),(61,4098)]),([1,2,81],7,5,[(4,7937),(41,259),(61,4866),(82,15873),(91,16129),(101,11526)]),([1,2,82],8,4,[(3,1793),(4,8193),(8,12801),(41,1598),(43,13599),(61,5378),(62,15361),(81,15873)]),([1,2,83],6,6,[(4,8449),(61,5634)]),([1,2,87],6,6,[(4,9217),(53,14368),(61,6146),(104,12096)]),([1,2,91],7,5,[(4,9473),(31,14081),(41,15105),(61,2564),(62,15617),(81,16129),(106,12296)]),([1,2,92],6,6,[(4,9729),(61,6658),(63,13337)]),([1,2,98],6,6,[(4,9985),(61,7682)]),([1,2,104],6,6,[(4,10497),(61,9218),(87,12096)]),([1,2,106],6,6,[(4,10753),(53,13072),(61,9474),(91,12296)]),([1,3,4],6,6,[(2,1),(6,15953),(8,14171),(61,11266),(62,14633)]),([1,3,31],6,6,[(2,769),(6,16209),(61,11778),(62,8274),(76,12587)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(16,1281),(31,1537),(41,1793),(43,2049),(61,2305),(62,2561),(63,2817),(64,3073),(82,3329),(91,3585)]),([1,2,3,6],15,5,[(4,257),(8,3841),(12,4097),(31,4353),(61,4609),(62,4865)]),([1,2,3,8],12,8,[(4,769),(6,3841),(61,5121),(62,5377)]),([1,2,3,31],13,7,[(4,1537),(6,4353),(61,5889),(62,6145)]),([1,2,3,41],12,8,[(4,1793),(61,6401),(62,6657),(82,6913)]),([1,2,3,61],15,5,[(4,2305),(6,4609),(8,5121),(31,5889),(41,6401),(62,258),(81,7169),(82,7425),(91,7681)]),([1,2,3,62],16,4,[(4,2561),(6,4865),(8,5377),(12,5633),(31,6145),(41,6657),(61,258),(63,7937),(64,8193),(65,6953),(70,8449),(76,8705),(82,8961),(91,9217),(93,9473),(98,9729)]),([1,2,3,82],12,8,[(4,3329),(41,6913),(61,7425),(62,8961)]),([1,2,4,5],13,7,[(3,1),(8,9985),(61,10241),(63,10497)]),([1,2,4,7],13,7,[(3,513),(8,10753),(61,11009),(64,11265)]),([1,2,4,8],17,3,[(3,769),(5,9985),(6,2365),(7,10753),(10,10301),(12,7771),(14,11069),(16,11521),(24,11777),(25,12033),(31,12289),(32,12545),(41,12801),(43,13057),(50,13313),(51,13569),(53,13825),(61,11522),(62,14081),(63,14337),(64,14593),(81,14849),(82,15105),(86,15361),(87,15617),(91,15873),(100,16129),(106,16385)]),([1,2,4,10],12,8,[(8,10301)]),([1,2,4,12],13,7,[(3,1025),(6,4669),(8,7771),(61,11778)]),([1,2,4,14],12,8,[(8,11069)]),([1,2,4,16],14,6,[(3,1281),(6,5181),(8,11521),(32,16641),(43,16897),(61,12546),(82,17153)]),([1,2,4,19],12,8,[]),([1,2,4,25],13,7,[(8,12033),(50,17409),(61,13314),(82,17665)]),([1,2,4,31],13,7,[(3,1537),(8,12289),(61,14082),(62,17921)]),([1,2,4,32],13,7,[(8,12545),(16,16641),(61,14594),(64,18177)]),([1,2,4,41],15,5,[(3,1793),(6,7229),(8,12801),(43,18433),(61,15106),(62,18689),(81,4099),(82,4926),(91,18945)]),([1,2,4,42],12,8,[]),([1,2,4,43],15,5,[(3,2049),(6,7485),(8,13057),(16,16897),(41,18433),(61,15362),(62,19201),(82,6175),(86,19457)]),([1,2,4,45],12,8,[]),([1,2,4,50],13,7,[(8,13313),(25,17409),(61,16130),(82,19713)]),([1,2,4,53],13,7,[(8,13825),(61,16386),(82,19969),(87,20225),(106,20481)]),([1,2,4,62],15,5,[(3,2561),(6,5949),(8,14081),(31,17921),(41,18689),(43,19201),(61,770),(82,20737),(91,20993)]),([1,2,4,63],13,7,[(3,2817),(5,10497),(8,14337),(61,9986)]),([1,2,4,64],13,7,[(3,3073),(7,11265),(8,14593),(32,18177),(61,10754)]),([1,2,4,70],12,8,[]),([1,2,4,73],12,8,[(61,12034)]),([1,2,4,75],12,8,[]),([1,2,4,81],13,7,[(8,14849),(41,4099),(61,12802),(82,21249)]),([1,2,4,82],16,4,[(3,3329),(6,6461),(8,15105),(16,17153),(25,17665),(41,4926),(43,6175),(50,19713),(53,19969),(61,13058),(62,20737),(81,21249),(86,21505),(87,21761),(91,22017)]),([1,2,4,83],12,8,[]),([1,2,4,84],12,8,[]),([1,2,4,86],13,7,[(8,15361),(43,19457),(61,13570),(82,21505)]),([1,2,4,87],13,7,[(8,15617),(53,20225),(61,13826),(82,21761)]),([1,2,4,91],14,6,[(3,3585),(8,15873),(41,18945),(61,11524),(62,20993),(82,22017),(106,22273)]),([1,2,4,92],12,8,[(61,14338)]),([1,2,4,98],12,8,[]),([1,2,4,100],12,8,[(8,16129)]),([1,2,4,104],12,8,[(61,15618)]),([1,2,4,106],13,7,[(8,16385),(53,20481),(61,15874),(91,22273)]),([1,2,5,63],12,8,[(4,10497),(92,17433)]),([1,2,6,8],12,8,[(3,3841),(4,2365)]),([1,2,6,12],12,8,[(3,4097),(4,4669)]),([1,2,6,62],13,7,[(3,4865),(4,5949),(31,22529),(61,1026)]),([1,2,7,64],12,8,[(4,11265),(32,20311)]),([1,2,8,16],13,7,[(4,11521),(32,22378),(61,16642)]),([1,2,8,43],12,8,[(4,13057),(82,22559)]),([1,2,8,82],12,8,[(4,15105),(41,5694),(43,22559),(61,16898)]),([1,2,16,32],12,8,[(4,16641),(8,22378),(61,18178),(64,20533)]),([1,2,25,50],12,8,[(4,17409),(73,10559)]),([1,2,31,62],15,5,[(3,6145),(4,17921),(6,22529),(61,2562),(76,19499),(91,22785)]),([1,2,31,76],12,8,[(61,17922),(62,19499)]),([1,2,31,91],12,8,[(61,772),(62,22785)]),([1,2,32,64],12,8,[(4,18177),(7,20311),(16,20533),(61,11266)]),([1,2,41,43],13,7,[(4,18433),(61,21506),(81,3843),(82,2622)]),([1,2,41,62],12,8,[(3,6657),(4,18689),(61,3330),(82,9534)]),([1,2,41,91],12,8,[(4,18945),(61,13060),(81,4355),(82,8766)]),([1,2,62,82],12,8,[(3,8961),(4,20737),(41,9534),(61,2050)]),([1,2,62,91],12,8,[(3,9217),(4,20993),(31,22785),(61,2306)]),([1,2,81,82],13,7,[(4,21249),(41,259),(43,22815),(61,18434)]),([1,2,81,91],12,8,[(41,4355),(61,15108)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(16,1025),(31,1281),(41,1537),(43,1793),(61,2049),(62,2305),(82,2561)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,2817),(16,3073),(43,3329),(61,3585),(62,3841),(82,4097)]),([1,2,3,4,12],21,9,[(6,769),(8,2817),(62,4353)]),([1,2,3,4,16],20,10,[(6,1025),(8,3073)]),([1,2,3,4,31],21,9,[(6,1281),(61,4609),(62,4865)]),([1,2,3,4,41],21,9,[(6,1537),(61,5121),(62,5377),(82,5633)]),([1,2,3,4,43],21,9,[(6,1793),(8,3329),(62,5889),(82,6145)]),([1,2,3,4,61],24,6,[(6,2049),(8,3585),(31,4609),(41,5121),(62,514),(82,6401),(91,6657)]),([1,2,3,4,62],25,5,[(6,2305),(8,3841),(12,4353),(31,4865),(41,5377),(43,5889),(61,514),(63,6913),(64,7169),(82,7425),(91,7681)]),([1,2,3,4,63],20,10,[(62,6913)]),([1,2,3,4,64],20,10,[(62,7169)]),([1,2,3,4,82],22,8,[(6,2561),(8,4097),(41,5633),(43,6145),(61,6401),(62,7425)]),([1,2,3,4,91],20,10,[(61,6657),(62,7681)]),([1,2,3,6,8],21,9,[(4,513),(12,7937),(62,8193)]),([1,2,3,6,12],22,8,[(4,769),(8,7937),(62,8705)]),([1,2,3,6,31],21,9,[(4,1281),(61,8961),(62,9217)]),([1,2,3,6,61],22,8,[(4,2049),(31,8961),(62,770)]),([1,2,3,6,62],25,5,[(4,2305),(8,8193),(9,8449),(12,8705),(31,9217),(61,770),(65,5673),(70,9473),(76,9729),(93,9985),(98,10241)]),([1,2,3,8,61],20,10,[(4,3585),(62,1026)]),([1,2,3,8,62],20,10,[(4,3841),(6,8193),(61,1026)]),([1,2,3,12,62],20,10,[(4,4353),(6,8705),(31,10497)]),([1,2,3,31,61],22,8,[(4,4609),(6,8961),(62,2306),(76,10753),(91,2820)]),([1,2,3,31,62],25,5,[(4,4865),(6,9217),(12,10497),(61,2306),(65,11009),(70,11265),(76,11521),(91,11777),(93,6226),(98,12033),(107,12289)]),([1,2,3,41,61],21,9,[(4,5121),(62,2562),(81,8451),(82,11070)]),([1,2,3,41,62],20,10,[(4,5377),(61,2562)]),([1,2,3,41,82],20,10,[(4,5633),(61,11070)]),([1,2,3,61,81],20,10,[(41,8451),(62,1538)]),([1,2,3,61,82],20,10,[(4,6401),(41,11070),(62,1794)]),([1,2,3,61,91],22,8,[(4,6657),(31,2820),(62,2050),(106,12545)]),([1,2,3,62,63],20,10,[(4,6913),(61,2)]),([1,2,3,62,64],20,10,[(4,7169),(61,258)]),([1,2,3,62,70],20,10,[(6,9473),(31,11265)]),([1,2,3,62,76],20,10,[(6,9729),(31,11521),(61,1282)]),([1,2,3,62,82],20,10,[(4,7425),(61,1794)]),([1,2,3,62,91],20,10,[(4,7681),(31,11777),(61,2050)]),([1,2,3,62,93],20,10,[(6,9985),(31,6226)]),([1,2,3,62,98],20,10,[(6,10241),(31,12033)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,61],20,10,[]),([1,2,4,5,63],20,10,[]),([1,2,4,7,8],21,9,[(16,12801)]),([1,2,4,7,61],20,10,[]),([1,2,4,7,64],20,10,[]),([1,2,4,8,16],25,5,[(3,3073),(6,3645),(7,12801),(12,6747),(24,12650),(32,13057),(41,13313),(43,13569),(51,13825),(61,13058),(62,14081),(64,14337),(82,14593),(86,14849),(91,15105),(106,15361)]),([1,2,4,8,24],20,10,[(16,12650)]),([1,2,4,8,25],20,10,[]),([1,2,4,8,31],20,10,[(61,14082)]),([1,2,4,8,32],22,8,[(16,13057),(61,14338),(64,15617)]),([1,2,4,8,41],22,8,[(16,13313),(43,15873),(61,14594),(82,8766)]),([1,2,4,8,43],24,6,[(3,3329),(6,6461),(16,13569),(41,15873),(61,14850),(82,9247),(86,11596)]),([1,2,4,8,50],21,9,[]),([1,2,4,8,51],20,10,[(16,13825)]),([1,2,4,8,53],21,9,[(61,15362)]),([1,2,4,8,62],22,8,[(3,3841),(6,4669),(16,14081),(61,3074)]),([1,2,4,8,63],20,10,[]),([1,2,4,8,64],21,9,[(16,14337),(32,15617),(61,12802)]),([1,2,4,8,81],20,10,[(61,13314)]),([1,2,4,8,82],24,6,[(3,4097),(6,5181),(16,14593),(41,8766),(43,9247),(61,13570),(86,16129)]),([1,2,4,8,86],22,8,[(16,14849),(43,11596),(61,13826),(82,16129)]),([1,2,4,8,87],20,10,[]),([1,2,4,8,91],22,8,[(16,15105),(61,13060),(106,16385)]),([1,2,4,8,100],20,10,[]),([1,2,4,8,106],21,9,[(16,15361),(61,15106),(91,16385)]),([1,2,4,16,32],21,9,[(8,13057),(61,15618),(64,16641)]),([1,2,4,16,43],20,10,[(8,13569),(82,10527)]),([1,2,4,16,82],20,10,[(8,14593),(43,10527)]),([1,2,4,25,50],20,10,[]),([1,2,4,25,82],20,10,[(41,10302)]),([1,2,4,31,62],22,8,[(3,4865),(6,10813),(61,3842)]),([1,2,4,32,64],20,10,[(8,15617),(16,16641)]),([1,2,4,41,43],22,8,[(8,15873),(61,16130),(81,7939),(82,2366),(86,16897)]),([1,2,4,41,62],20,10,[(3,5377),(61,4098),(82,10046)]),([1,2,4,41,91],20,10,[(61,13572),(82,9790)]),([1,2,4,43,62],20,10,[(3,5889),(82,12319)]),([1,2,4,43,86],22,8,[(8,11596),(41,16897),(82,4895)]),([1,2,4,50,82],20,10,[(43,12063)]),([1,2,4,53,82],20,10,[(43,11295)]),([1,2,4,53,87],20,10,[]),([1,2,4,53,106],20,10,[(61,16386),(91,16656)]),([1,2,4,62,82],21,9,[(3,7425),(41,10046),(43,12319),(61,3330)]),([1,2,4,62,91],20,10,[(3,7681),(61,3586)]),([1,2,4,81,82],21,9,[(41,771),(43,11807),(61,15874)]),([1,2,4,82,86],21,9,[(8,16129),(41,8254),(43,4895)]),([1,2,4,82,87],20,10,[(41,9534)]),([1,2,4,82,91],20,10,[(41,9790),(61,14852)]),([1,2,4,91,106],21,9,[(8,16385),(53,16656),(61,13064)]),([1,2,6,31,62],21,9,[(3,9217),(4,10813),(61,4354)]),([1,2,31,62,91],21,9,[(3,11777),(61,516),(76,16939)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(43,513),(61,769),(62,1025),(82,1281)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1537),(61,1793),(62,2049)]),([1,2,3,4,6,16],30,12,[(8,257)]),([1,2,3,4,6,31],31,11,[(62,2305)]),([1,2,3,4,6,41],30,12,[]),([1,2,3,4,6,43],30,12,[(8,513)]),([1,2,3,4,6,61],33,9,[(8,769),(12,1793),(62,2)]),([1,2,3,4,6,62],36,6,[(8,1025),(12,2049),(31,2305),(61,2),(65,2561),(82,2817)]),([1,2,3,4,6,82],31,11,[(8,1281),(62,2817)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],32,10,[(6,257),(61,3073)]),([1,2,3,4,8,43],31,11,[(6,513),(82,3585)]),([1,2,3,4,8,61],33,9,[(6,769),(16,3073),(62,258),(91,3841)]),([1,2,3,4,8,62],33,9,[(6,1025),(31,3329),(61,258)]),([1,2,3,4,8,82],31,11,[(6,1281),(43,3585)]),([1,2,3,4,12,62],31,11,[(6,2049)]),([1,2,3,4,31,61],31,11,[(62,1026)]),([1,2,3,4,31,62],34,8,[(6,2305),(8,3329),(61,1026),(76,4097)]),([1,2,3,4,41,61],31,11,[(62,1282),(82,4353)]),([1,2,3,4,41,62],30,12,[(61,1282)]),([1,2,3,4,41,82],31,11,[(43,2622),(61,4353)]),([1,2,3,4,43,62],30,12,[]),([1,2,3,4,43,82],31,11,[(8,3585),(41,2622)]),([1,2,3,4,61,82],31,11,[(41,4353),(62,514)]),([1,2,3,4,61,91],32,10,[(8,3841),(62,770)]),([1,2,3,4,62,63],30,12,[]),([1,2,3,4,62,64],30,12,[]),([1,2,3,4,62,82],31,11,[(6,2817),(61,514)]),([1,2,3,4,62,91],30,12,[(61,770)]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,62],31,11,[(4,1025)]),([1,2,3,6,9,62],30,12,[]),([1,2,3,6,12,62],33,9,[(4,2049),(31,4609),(61,1538)]),([1,2,3,6,31,61],30,12,[(62,2050)]),([1,2,3,6,31,62],35,7,[(4,2305),(12,4609),(61,2050),(65,4393),(76,4865),(93,3666)]),([1,2,3,6,62,70],30,12,[]),([1,2,3,6,62,76],30,12,[(31,4865)]),([1,2,3,6,62,93],30,12,[(31,3666)]),([1,2,3,6,62,98],30,12,[]),([1,2,3,12,31,62],30,12,[(6,4609)]),([1,2,3,31,61,76],30,12,[(62,2306)]),([1,2,3,31,62,65],30,12,[(6,4393)]),([1,2,3,31,62,70],30,12,[]),([1,2,3,31,62,76],33,9,[(4,4097),(6,4865),(61,2306)]),([1,2,3,31,62,91],31,11,[(61,4)]),([1,2,3,31,62,98],30,12,[]),([1,2,3,31,62,107],30,12,[]),([1,2,3,61,91,106],30,12,[]),([1,2,4,7,8,16],30,12,[]),([1,2,4,8,16,32],34,8,[(6,3133),(12,3931),(43,5121),(61,5377),(64,5437),(86,5633)]),([1,2,4,8,16,41],30,12,[]),([1,2,4,8,16,43],33,9,[(32,5121),(61,5634),(82,4639),(86,4940)]),([1,2,4,8,16,51],30,12,[]),([1,2,4,8,16,62],30,12,[]),([1,2,4,8,16,64],31,11,[(32,5437)]),([1,2,4,8,16,82],32,10,[(43,4639),(61,5122)]),([1,2,4,8,16,86],32,10,[(32,5633),(43,4940)]),([1,2,4,8,16,91],31,11,[(61,5378)]),([1,2,4,8,16,106],30,12,[]),([1,2,4,8,32,64],30,12,[(16,5437)]),([1,2,4,8,41,43],31,11,[(82,2110)]),([1,2,4,8,82,86],31,11,[(43,2335)]),([1,2,4,8,91,106],30,12,[(61,5380)]),([1,2,4,16,32,64],30,12,[(8,5437)]),([1,2,4,41,43,86],30,12,[(82,1086)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger121_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(62,513)]),([1,2,3,4,6,8,16],44,12,[(12,1)]),([1,2,3,4,6,8,43],42,14,[]),([1,2,3,4,6,8,61],44,12,[(62,2)]),([1,2,3,4,6,8,62],46,10,[(12,513),(31,769),(61,2)]),([1,2,3,4,6,8,82],42,14,[]),([1,2,3,4,6,12,24],42,14,[(8,257)]),([1,2,3,4,6,12,61],42,14,[(62,258)]),([1,2,3,4,6,12,62],46,10,[(8,513),(31,1025),(61,258)]),([1,2,3,4,6,31,62],46,10,[(8,769),(12,1025),(61,514)]),([1,2,3,4,6,62,65],42,14,[]),([1,2,3,4,6,62,82],42,14,[]),([1,2,3,4,8,16,61],42,14,[]),([1,2,3,4,8,31,62],42,14,[(6,769)]),([1,2,3,4,8,43,82],42,14,[]),([1,2,3,4,8,61,91],42,14,[]),([1,2,3,4,31,62,76],42,14,[(61,770)]),([1,2,3,4,41,61,82],42,14,[]),([1,2,3,6,12,31,62],44,12,[(4,1025)]),([1,2,3,6,31,62,76],44,12,[(61,1026)]),([1,2,4,8,16,32,43],42,14,[]),([1,2,4,8,16,32,61],44,12,[]),([1,2,4,8,16,32,86],42,14,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals121 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,62],2,2),([1,2,3,4,6,8,31,62],0,4),([1,2,3,4,6,12,31,62],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows121 : ℕ → List (List ℕ)
  | 1 => ledger121_1.map Prod.fst
  | 2 => ledger121_2.map Prod.fst
  | 3 => ledger121_3.map Prod.fst
  | 4 => ledger121_4.map Prod.fst
  | 5 => ledger121_5.map Prod.fst
  | 6 => ledger121_6.map Prod.fst
  | 7 => ledger121_7.map Prod.fst
  | 8 => terminals121.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse121_ok : InverseCheck 121 inverse121 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights121_ok : WeightCheck 121 inverse121 weights121 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal121_ok : (terminals121.all (checkSpecialTerminal 121)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers121_ok : ∀ n : Fin 9, ((rows121 n.val).all (checkSpecialMembers 121)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_1_0 : (((ledger121_1.drop 0).take 12).all (fastCheckPlan 121 1 inverse121 weights121 (rows121 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_1_ok : ledger121_1.all (fastCheckPlan 121 1 inverse121 weights121 (rows121 2)) = true := by
  conv_lhs => rw [show ledger121_1 = ((ledger121_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted121_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_2_0 : (((ledger121_2.drop 0).take 12).all (fastCheckPlan 121 2 inverse121 weights121 (rows121 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_2_ok : ledger121_2.all (fastCheckPlan 121 2 inverse121 weights121 (rows121 3)) = true := by
  conv_lhs => rw [show ledger121_2 = ((ledger121_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted121_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_3_0 : (((ledger121_3.drop 0).take 12).all (fastCheckPlan 121 3 inverse121 weights121 (rows121 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_3_1 : (((ledger121_3.drop 12).take 12).all (fastCheckPlan 121 3 inverse121 weights121 (rows121 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_3_2 : (((ledger121_3.drop 24).take 12).all (fastCheckPlan 121 3 inverse121 weights121 (rows121 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_3_ok : ledger121_3.all (fastCheckPlan 121 3 inverse121 weights121 (rows121 4)) = true := by
  conv_lhs => rw [show ledger121_3 = ((ledger121_3.drop 0).take 12) ++ ((ledger121_3.drop 12).take 12) ++ ((ledger121_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted121_3_0,accepted121_3_1,accepted121_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_4_0 : (((ledger121_4.drop 0).take 12).all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_4_1 : (((ledger121_4.drop 12).take 12).all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_4_2 : (((ledger121_4.drop 24).take 12).all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_4_3 : (((ledger121_4.drop 36).take 12).all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_4_4 : (((ledger121_4.drop 48).take 12).all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_4_5 : (((ledger121_4.drop 60).take 12).all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_4_ok : ledger121_4.all (fastCheckPlan 121 4 inverse121 weights121 (rows121 5)) = true := by
  conv_lhs => rw [show ledger121_4 = ((ledger121_4.drop 0).take 12) ++ ((ledger121_4.drop 12).take 12) ++ ((ledger121_4.drop 24).take 12) ++ ((ledger121_4.drop 36).take 12) ++ ((ledger121_4.drop 48).take 12) ++ ((ledger121_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted121_4_0,accepted121_4_1,accepted121_4_2,accepted121_4_3,accepted121_4_4,accepted121_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_0 : (((ledger121_5.drop 0).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_1 : (((ledger121_5.drop 12).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_2 : (((ledger121_5.drop 24).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_3 : (((ledger121_5.drop 36).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_4 : (((ledger121_5.drop 48).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_5 : (((ledger121_5.drop 60).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_6 : (((ledger121_5.drop 72).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_5_7 : (((ledger121_5.drop 84).take 12).all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_5_ok : ledger121_5.all (fastCheckPlan 121 5 inverse121 weights121 (rows121 6)) = true := by
  conv_lhs => rw [show ledger121_5 = ((ledger121_5.drop 0).take 12) ++ ((ledger121_5.drop 12).take 12) ++ ((ledger121_5.drop 24).take 12) ++ ((ledger121_5.drop 36).take 12) ++ ((ledger121_5.drop 48).take 12) ++ ((ledger121_5.drop 60).take 12) ++ ((ledger121_5.drop 72).take 12) ++ ((ledger121_5.drop 84).take 12) from rfl]
  simp only [List.all_append,accepted121_5_0,accepted121_5_1,accepted121_5_2,accepted121_5_3,accepted121_5_4,accepted121_5_5,accepted121_5_6,accepted121_5_7,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_6_0 : (((ledger121_6.drop 0).take 12).all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_6_1 : (((ledger121_6.drop 12).take 12).all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_6_2 : (((ledger121_6.drop 24).take 12).all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_6_3 : (((ledger121_6.drop 36).take 12).all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_6_4 : (((ledger121_6.drop 48).take 12).all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_6_5 : (((ledger121_6.drop 60).take 12).all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_6_ok : ledger121_6.all (fastCheckPlan 121 6 inverse121 weights121 (rows121 7)) = true := by
  conv_lhs => rw [show ledger121_6 = ((ledger121_6.drop 0).take 12) ++ ((ledger121_6.drop 12).take 12) ++ ((ledger121_6.drop 24).take 12) ++ ((ledger121_6.drop 36).take 12) ++ ((ledger121_6.drop 48).take 12) ++ ((ledger121_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted121_6_0,accepted121_6_1,accepted121_6_2,accepted121_6_3,accepted121_6_4,accepted121_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_7_0 : (((ledger121_7.drop 0).take 12).all (fastCheckPlan 121 7 inverse121 weights121 (rows121 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted121_7_1 : (((ledger121_7.drop 12).take 12).all (fastCheckPlan 121 7 inverse121 weights121 (rows121 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage121_7_ok : ledger121_7.all (fastCheckPlan 121 7 inverse121 weights121 (rows121 8)) = true := by
  conv_lhs => rw [show ledger121_7 = ((ledger121_7.drop 0).take 12) ++ ((ledger121_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted121_7_0,accepted121_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_1_ok (r : List ℕ) (hr : r ∈ rows121 1) :
    ∃ p t s, fastCheckPlan 121 1 inverse121 weights121 (rows121 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_2_ok (r : List ℕ) (hr : r ∈ rows121 2) :
    ∃ p t s, fastCheckPlan 121 2 inverse121 weights121 (rows121 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_3_ok (r : List ℕ) (hr : r ∈ rows121 3) :
    ∃ p t s, fastCheckPlan 121 3 inverse121 weights121 (rows121 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_4_ok (r : List ℕ) (hr : r ∈ rows121 4) :
    ∃ p t s, fastCheckPlan 121 4 inverse121 weights121 (rows121 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_5_ok (r : List ℕ) (hr : r ∈ rows121 5) :
    ∃ p t s, fastCheckPlan 121 5 inverse121 weights121 (rows121 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_6_ok (r : List ℕ) (hr : r ∈ rows121 6) :
    ∃ p t s, fastCheckPlan 121 6 inverse121 weights121 (rows121 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps121_7_ok (r : List ℕ) (hr : r ∈ rows121 7) :
    ∃ p t s, fastCheckPlan 121 7 inverse121 weights121 (rows121 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage121_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial121 : NumericSpecialCertificate 121 inverse121 weights121 rows121 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers121_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps121_1_ok r hr
    · exact steps121_2_ok r hr
    · exact steps121_3_ok r hr
    · exact steps121_4_ok r hr
    · exact steps121_5_ok r hr
    · exact steps121_6_ok r hr
    · exact steps121_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal121_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special121 (hc : (121:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 121 (coefUnits8 121 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 121) hc inverse121_ok weights121_ok certSpecial121⟩
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse143 : ℕ := 132805257143102850930404025760879199867444231699304259084080627068440841118410757090259622247634242482980348988955534292231175187878188901483500308211549646379625197710292349510759359767367705652120310246663405113758859241747120724045707118789978366872096659885514172862609747744844427443289799187907551536207609697266504537381554094571778474240
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights143 : ℕ := 2743062197896092244026228774353782984215184689043346708460077926700825496649923635164814452638553990509564493523095601723674285083419247238750199838758971467339495126459628791739844727958280059199779706775729483006636219485489214757083263986442727324221375932505876038119401698178319408711087017848733696
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(36,516),(48,259),(49,769),(72,2),(73,1025),(96,1097),(108,817)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(21,1537),(29,1793),(36,2049),(37,2305),(42,2561),(48,2817),(49,3073),(50,3329),(58,3585),(72,258),(73,3841),(74,4097),(75,4353),(82,4609),(87,4865),(96,5121),(97,5377),(98,5633),(103,5889),(108,6145),(109,6401),(116,6657)]),([1,3],2,4,[(2,1),(4,6913),(6,2864),(72,770),(73,5216),(108,7169)]),([1,4],2,4,[(2,257),(3,6913),(8,2084),(49,7276),(72,1282)]),([1,49],2,4,[(2,3073),(4,7276),(48,6915),(72,5634),(96,3913),(98,6252)]),([1,73],2,4,[(2,3841),(3,5216),(72,2),(108,3121)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(49,769),(72,1025),(73,1281),(96,1537),(108,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1096),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(21,3841),(24,4097),(25,4353),(29,4609),(31,4865),(36,5121),(37,5377),(42,5633),(48,5889),(49,6145),(50,6401),(51,6657),(53,6913),(58,7169),(62,7425),(63,7681),(72,2562),(73,7937),(74,8193),(75,8449),(82,8705),(84,8961),(87,9217),(89,9473),(96,9729),(97,9985),(98,10241),(100,10497),(103,10753),(108,11009),(109,11265),(116,11521),(120,11777),(126,12033)]),([1,2,5],6,6,[(4,2049),(72,2818),(74,12289)]),([1,2,6],7,5,[(3,257),(4,1096),(8,12545),(12,12801),(72,3074),(73,13057)]),([1,2,7],6,6,[(4,2305),(72,3330),(75,13313)]),([1,2,8],7,5,[(3,513),(4,2561),(6,12545),(16,13569),(49,13825),(72,3586),(98,14081)]),([1,2,21],6,6,[(4,3841),(42,14337),(72,5634),(82,13387)]),([1,2,29],6,6,[(4,4609),(58,12362),(72,7170)]),([1,2,36],7,5,[(4,5121),(18,13576),(48,14593),(72,2564),(73,14849),(96,15105),(108,15361)]),([1,2,37],6,6,[(4,5377),(72,8194),(74,15617)]),([1,2,42],6,6,[(4,5633),(21,14337),(72,8962)]),([1,2,48],7,5,[(4,5889),(24,12806),(36,14593),(49,15873),(72,9730),(96,259)]),([1,2,49],8,4,[(3,769),(4,6145),(8,13825),(48,15873),(72,10242),(73,16129),(96,1353),(98,16385)]),([1,2,50],6,6,[(4,6401),(72,10498)]),([1,2,58],6,6,[(4,7169),(29,12362),(72,11522),(116,15653)]),([1,2,73],8,4,[(3,1281),(4,7937),(6,13057),(36,14849),(49,16129),(72,2),(96,16897),(108,16433)]),([1,2,74],6,6,[(4,8193),(5,12289),(37,15617),(72,2050)]),([1,2,75],6,6,[(4,8449),(7,13313),(72,2306),(109,14357)]),([1,2,82],6,6,[(4,8705),(21,13387),(72,3842)]),([1,2,87],6,6,[(4,9217),(72,4866)]),([1,2,96],8,4,[(3,1537),(4,9729),(36,15105),(48,259),(49,1353),(72,6146),(73,16897),(98,17153)]),([1,2,97],6,6,[(4,9985),(72,6658)]),([1,2,98],7,5,[(4,10241),(8,14081),(49,16385),(53,16641),(72,6914),(96,17153)]),([1,2,103],6,6,[(4,10753),(72,7682)]),([1,2,108],7,5,[(3,1793),(4,11009),(36,15361),(54,16738),(72,7938),(73,16433)]),([1,2,109],6,6,[(4,11265),(72,8450),(75,14357)]),([1,2,116],6,6,[(4,11521),(58,15653),(72,9474)]),([1,3,4],6,6,[(2,1),(6,15920),(8,15396),(72,12546),(73,17248)]),([1,3,108],6,6,[(2,1793),(6,14640),(54,14178),(72,13058),(73,6193)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(21,1281),(49,1537),(72,1793),(73,2049),(74,2305),(75,2561),(96,2817),(98,3073),(108,3329)]),([1,2,3,6],15,5,[(4,257),(8,3585),(12,3841),(72,4097),(73,4353),(108,4609)]),([1,2,3,8],12,8,[(4,769),(6,3585),(73,4865)]),([1,2,3,49],12,8,[(4,1537),(72,6401),(73,6657),(96,6913)]),([1,2,3,72],15,5,[(4,1793),(6,4097),(36,5377),(48,6145),(49,6401),(73,258),(96,7425),(108,7681)]),([1,2,3,73],16,4,[(4,2049),(6,4353),(8,4865),(12,5121),(36,5633),(38,5889),(49,6657),(54,7169),(72,258),(74,7937),(75,8193),(76,7008),(82,8449),(87,8705),(96,8961),(103,9217),(108,9473)]),([1,2,3,96],12,8,[(4,2817),(49,6913),(72,7425),(73,8961)]),([1,2,3,108],13,7,[(4,3329),(6,4609),(72,7681),(73,9473)]),([1,2,4,5],13,7,[(3,1),(8,9729),(72,9985),(74,10241)]),([1,2,4,7],13,7,[(3,513),(8,10497),(49,10753),(72,11009),(75,11265)]),([1,2,4,8],17,3,[(3,769),(5,9729),(6,1864),(7,10497),(10,10056),(12,5412),(14,11080),(16,11521),(21,11777),(24,12033),(25,12289),(32,12545),(36,12801),(42,13057),(48,13313),(49,13569),(50,13825),(53,14081),(58,14337),(62,14593),(72,11522),(73,14849),(74,15105),(75,15361),(84,15617),(89,15873),(96,16129),(97,16385),(98,16641),(106,16897),(108,17153),(109,17409),(116,17665),(126,17921)]),([1,2,4,10],12,8,[(8,10056)]),([1,2,4,12],13,7,[(3,1025),(6,4168),(8,5412),(72,12034)]),([1,2,4,14],12,8,[(8,11080)]),([1,2,4,16],13,7,[(8,11521),(72,12546)]),([1,2,4,21],13,7,[(3,1281),(8,11777),(42,18177),(49,18433),(72,13058)]),([1,2,4,24],12,8,[(8,12033),(72,13314)]),([1,2,4,25],12,8,[(8,12289),(72,13826)]),([1,2,4,29],12,8,[(72,14338)]),([1,2,4,31],12,8,[(72,14594)]),([1,2,4,36],13,7,[(8,12801),(72,11524)]),([1,2,4,37],12,8,[(72,15106)]),([1,2,4,42],13,7,[(8,13057),(21,18177),(49,18689),(72,15618)]),([1,2,4,48],13,7,[(8,13313),(49,18945),(72,16130),(96,3843)]),([1,2,4,49],16,4,[(3,1537),(6,7496),(7,10753),(8,13569),(21,18433),(42,18689),(48,18945),(53,19201),(58,19457),(72,16642),(73,19713),(96,4425),(98,9580),(116,19969)]),([1,2,4,50],12,8,[(8,13825)]),([1,2,4,51],12,8,[]),([1,2,4,53],13,7,[(8,14081),(49,19201),(72,16898),(98,20225)]),([1,2,4,58],13,7,[(8,14337),(49,19457),(72,17666),(116,20481)]),([1,2,4,62],12,8,[(8,14593)]),([1,2,4,63],12,8,[(72,17922)]),([1,2,4,73],15,5,[(3,2049),(6,7752),(8,14849),(49,19713),(72,770),(96,20737),(98,20993),(108,21249)]),([1,2,4,74],13,7,[(3,2305),(5,10241),(8,15105),(72,9730)]),([1,2,4,75],13,7,[(3,2561),(7,11265),(8,15361),(72,10498)]),([1,2,4,82],12,8,[(72,11778)]),([1,2,4,84],12,8,[(8,15617),(72,12290)]),([1,2,4,87],12,8,[]),([1,2,4,89],12,8,[(8,15873)]),([1,2,4,96],15,5,[(3,2817),(6,6216),(8,16129),(48,3843),(49,4425),(72,13570),(73,20737),(98,21505)]),([1,2,4,97],12,8,[(8,16385)]),([1,2,4,98],15,5,[(3,3073),(6,6472),(8,16641),(49,9580),(53,20225),(72,14082),(73,20993),(96,21505)]),([1,2,4,100],12,8,[]),([1,2,4,103],12,8,[]),([1,2,4,108],13,7,[(3,3329),(8,17153),(72,14850),(73,21249)]),([1,2,4,109],12,8,[(8,17409),(72,15362)]),([1,2,4,116],13,7,[(8,17665),(49,19969),(58,20481),(72,15874)]),([1,2,4,120],12,8,[(72,16386)]),([1,2,4,126],12,8,[(8,17921),(72,17410)]),([1,2,5,74],12,8,[(4,10241),(37,20538)]),([1,2,6,8],12,8,[(3,3585),(4,1864)]),([1,2,6,12],12,8,[(3,3841),(4,4168)]),([1,2,6,73],13,7,[(3,4353),(4,7752),(72,1026),(108,21761)]),([1,2,7,75],12,8,[(4,11265),(109,18197)]),([1,2,8,16],12,8,[(4,11521)]),([1,2,8,49],12,8,[(4,13569),(96,5193),(98,21868)]),([1,2,8,98],12,8,[(4,16641),(49,21868)]),([1,2,21,42],12,8,[(4,18177),(82,11339)]),([1,2,36,48],12,8,[(72,13572),(96,4611)]),([1,2,36,73],12,8,[(3,5633),(72,1794),(108,22017)]),([1,2,36,96],12,8,[(48,4611),(49,7241),(72,16644)]),([1,2,36,108],12,8,[(72,772),(73,22017)]),([1,2,37,74],12,8,[(5,20538),(72,10242)]),([1,2,48,49],13,7,[(4,18945),(72,21506),(96,259),(98,22124)]),([1,2,49,73],12,8,[(3,6657),(4,19713),(72,3074),(96,5961)]),([1,2,49,98],15,5,[(4,9580),(8,21868),(48,22124),(53,21356),(72,20226),(96,2121)]),([1,2,53,98],12,8,[(4,20225),(49,21356)]),([1,2,73,96],12,8,[(3,8961),(4,20737),(49,5961),(72,1538)]),([1,2,96,98],13,7,[(4,21505),(48,3587),(49,2121),(72,19202)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(21,1025),(24,1281),(49,1537),(72,1793),(73,2049),(96,2305),(98,2561),(108,2817)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,3073),(16,3329),(49,3585),(72,3841),(73,4097),(98,4353)]),([1,2,3,4,12],21,9,[(6,769),(8,3073),(72,4609),(73,4865)]),([1,2,3,4,21],20,10,[(6,1025)]),([1,2,3,4,49],22,8,[(6,1537),(8,3585),(72,5377),(73,5633),(96,5889),(98,6145)]),([1,2,3,4,72],24,6,[(6,1793),(8,3841),(12,4609),(36,5121),(49,5377),(73,514),(96,6401),(108,6657)]),([1,2,3,4,73],25,5,[(6,2049),(8,4097),(12,4865),(49,5633),(72,514),(74,6913),(75,7169),(96,7425),(98,7681),(108,7937)]),([1,2,3,4,74],20,10,[(73,6913)]),([1,2,3,4,75],20,10,[(73,7169)]),([1,2,3,4,96],21,9,[(6,2305),(49,5889),(72,6401),(73,7425)]),([1,2,3,4,98],21,9,[(6,2561),(8,4353),(49,6145),(73,7681)]),([1,2,3,4,108],21,9,[(6,2817),(72,6657),(73,7937)]),([1,2,3,6,8],21,9,[(4,513),(12,8193),(73,8449)]),([1,2,3,6,12],22,8,[(4,769),(8,8193),(24,8961),(72,9217),(73,9473)]),([1,2,3,6,72],22,8,[(4,1793),(12,9217),(36,9729),(73,770),(108,10497)]),([1,2,3,6,73],25,5,[(4,2049),(8,8449),(9,8705),(12,9473),(36,9985),(38,10241),(72,770),(76,5984),(82,10753),(87,11009),(103,11265),(108,11521)]),([1,2,3,6,108],21,9,[(4,2817),(72,10497),(73,11521)]),([1,2,3,8,73],20,10,[(4,4097),(6,8449)]),([1,2,3,12,73],20,10,[(4,4865),(6,9473),(72,1282)]),([1,2,3,36,72],22,8,[(4,5121),(6,9729),(18,11777),(73,1794),(108,3076)]),([1,2,3,36,73],20,10,[(6,9985),(72,1794),(108,12289)]),([1,2,3,38,73],20,10,[(6,10241),(108,6193)]),([1,2,3,48,72],20,10,[(73,2306),(96,8707)]),([1,2,3,49,72],20,10,[(4,5377),(73,2562),(96,12545)]),([1,2,3,49,73],20,10,[(4,5633),(72,2562)]),([1,2,3,49,96],20,10,[(4,5889),(72,12545)]),([1,2,3,54,73],20,10,[(72,2818),(108,13057)]),([1,2,3,72,96],21,9,[(4,6401),(48,8707),(49,12545),(73,1538)]),([1,2,3,72,108],22,8,[(4,6657),(6,10497),(36,3076),(54,12801),(73,2050)]),([1,2,3,73,74],20,10,[(4,6913),(72,2)]),([1,2,3,73,75],20,10,[(4,7169),(72,258)]),([1,2,3,73,82],20,10,[(6,10753),(72,1026)]),([1,2,3,73,87],20,10,[(6,11009),(108,13313)]),([1,2,3,73,96],20,10,[(4,7425),(72,1538)]),([1,2,3,73,103],20,10,[(6,11265),(108,13569)]),([1,2,3,73,108],25,5,[(4,7937),(6,11521),(19,12033),(36,12289),(38,6193),(54,13057),(72,2050),(76,12640),(87,13313),(103,13569)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,72],20,10,[]),([1,2,4,5,74],20,10,[]),([1,2,4,7,8],21,9,[]),([1,2,4,7,49],20,10,[(96,10825)]),([1,2,4,7,72],20,10,[]),([1,2,4,7,75],20,10,[]),([1,2,4,8,16],24,6,[(3,3329),(6,3912),(12,5156),(24,11794),(32,13825),(48,14081),(49,14337),(53,14593),(72,13826),(96,14849),(98,15105)]),([1,2,4,8,21],20,10,[]),([1,2,4,8,24],21,9,[(6,4680),(12,9764),(16,11794),(72,14082)]),([1,2,4,8,25],20,10,[]),([1,2,4,8,32],20,10,[(16,13825)]),([1,2,4,8,36],20,10,[(72,13828)]),([1,2,4,8,42],21,9,[]),([1,2,4,8,48],21,9,[(16,14081),(49,15361),(72,14850),(96,8963)]),([1,2,4,8,49],24,6,[(3,3585),(6,6472),(16,14337),(48,15361),(53,15617),(72,15106),(96,9545),(98,11628)]),([1,2,4,8,50],20,10,[]),([1,2,4,8,53],22,8,[(16,14593),(49,15617),(98,13110)]),([1,2,4,8,58],20,10,[]),([1,2,4,8,62],20,10,[]),([1,2,4,8,73],22,8,[(3,4097),(6,6728),(72,3330)]),([1,2,4,8,74],20,10,[]),([1,2,4,8,75],20,10,[]),([1,2,4,8,84],20,10,[]),([1,2,4,8,89],20,10,[]),([1,2,4,8,96],22,8,[(16,14849),(48,8963),(49,9545),(72,14338),(98,15873)]),([1,2,4,8,97],20,10,[]),([1,2,4,8,98],24,6,[(3,4353),(6,5448),(16,15105),(49,11628),(53,13110),(72,14594),(96,15873)]),([1,2,4,8,106],20,10,[]),([1,2,4,8,108],20,10,[]),([1,2,4,8,109],20,10,[]),([1,2,4,8,116],21,9,[]),([1,2,4,8,126],20,10,[]),([1,2,4,21,42],20,10,[]),([1,2,4,21,49],20,10,[(96,11337)]),([1,2,4,42,49],20,10,[(98,13676)]),([1,2,4,48,49],21,9,[(8,15361),(72,15874),(96,771),(98,12396)]),([1,2,4,49,53],21,9,[(8,15617),(96,8521),(98,8044)]),([1,2,4,49,58],20,10,[(96,11081)]),([1,2,4,49,73],21,9,[(3,5633),(72,4354),(96,10313),(98,12140)]),([1,2,4,49,116],20,10,[(98,13420)]),([1,2,4,53,98],22,8,[(8,13110),(49,8044),(96,16129)]),([1,2,4,58,116],20,10,[]),([1,2,4,73,96],20,10,[(3,7425),(49,10313),(72,3586)]),([1,2,4,73,98],20,10,[(3,7681),(49,12140)]),([1,2,4,73,108],22,8,[(3,7937),(6,12872),(72,4098)]),([1,2,4,96,98],22,8,[(8,15873),(48,8195),(49,2121),(53,16129),(72,15618)]),([1,2,6,73,108],21,9,[(3,11521),(4,12872),(72,4866)]),([1,2,36,73,108],21,9,[(3,12289),(54,16226),(72,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(24,513),(49,769),(72,1025),(73,1281),(98,1537)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1793),(72,2049),(73,2305)]),([1,2,3,4,6,21],30,12,[]),([1,2,3,4,6,24],30,12,[(8,513),(12,1793)]),([1,2,3,4,6,49],31,11,[(8,769),(73,2561)]),([1,2,3,4,6,72],33,9,[(8,1025),(12,2049),(73,2)]),([1,2,3,4,6,73],36,6,[(8,1281),(12,2305),(49,2561),(72,2),(76,2817),(108,3073)]),([1,2,3,4,6,96],30,12,[]),([1,2,3,4,6,98],30,12,[(8,1537)]),([1,2,3,4,6,108],31,11,[(73,3073)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],31,11,[(6,257)]),([1,2,3,4,8,49],31,11,[(6,769),(98,3329)]),([1,2,3,4,8,72],32,10,[(6,1025),(73,258)]),([1,2,3,4,8,73],33,9,[(6,1281),(72,258),(108,3585)]),([1,2,3,4,8,98],31,11,[(6,1537),(49,3329)]),([1,2,3,4,12,72],30,12,[(6,2049),(73,514)]),([1,2,3,4,12,73],31,11,[(6,2305),(72,514)]),([1,2,3,4,36,72],31,11,[(73,1026)]),([1,2,3,4,49,72],31,11,[(73,1538),(96,3841)]),([1,2,3,4,49,73],31,11,[(6,2561),(72,1538)]),([1,2,3,4,49,96],31,11,[(72,3841),(98,2889)]),([1,2,3,4,49,98],31,11,[(8,3329),(96,2889)]),([1,2,3,4,72,96],31,11,[(49,3841),(73,770)]),([1,2,3,4,72,108],31,11,[(73,1282)]),([1,2,3,4,73,74],30,12,[]),([1,2,3,4,73,75],30,12,[]),([1,2,3,4,73,96],30,12,[(72,770)]),([1,2,3,4,73,98],30,12,[]),([1,2,3,4,73,108],34,8,[(6,3073),(8,3585),(54,4097),(72,1282)]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,73],31,11,[(4,1281)]),([1,2,3,6,9,73],30,12,[]),([1,2,3,6,12,24],30,12,[(4,1793)]),([1,2,3,6,12,72],30,12,[(4,2049),(73,1794)]),([1,2,3,6,12,73],33,9,[(4,2305),(72,1794),(108,4353)]),([1,2,3,6,36,72],30,12,[(73,2050)]),([1,2,3,6,36,73],30,12,[(72,2050),(108,4609)]),([1,2,3,6,38,73],30,12,[(108,3377)]),([1,2,3,6,72,108],30,12,[(73,2306)]),([1,2,3,6,73,82],30,12,[]),([1,2,3,6,73,87],30,12,[]),([1,2,3,6,73,103],30,12,[]),([1,2,3,6,73,108],35,7,[(4,3073),(12,4353),(36,4609),(38,3377),(54,4865),(72,2306),(76,3936)]),([1,2,3,18,36,72],30,12,[]),([1,2,3,19,73,108],30,12,[]),([1,2,3,36,73,108],31,11,[(6,4609),(72,4)]),([1,2,3,49,72,96],30,12,[(4,3841)]),([1,2,3,54,72,108],30,12,[(73,3074)]),([1,2,3,54,73,108],33,9,[(4,4097),(6,4865),(72,3074)]),([1,2,3,73,87,108],30,12,[]),([1,2,3,73,103,108],30,12,[]),([1,2,4,8,16,32],31,11,[]),([1,2,4,8,16,48],30,12,[]),([1,2,4,8,16,49],31,11,[(98,4460)]),([1,2,4,8,16,53],31,11,[(98,4918)]),([1,2,4,8,16,96],30,12,[]),([1,2,4,8,16,98],32,10,[(49,4460),(53,4918)]),([1,2,4,8,48,49],30,12,[(96,1795),(98,4716)]),([1,2,4,8,49,53],31,11,[(98,3180)]),([1,2,4,8,96,98],31,11,[(49,2377)]),([1,2,4,53,96,98],30,12,[(49,1353)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger143_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(73,513)]),([1,2,3,4,6,8,16],43,13,[(12,1)]),([1,2,3,4,6,8,24],42,14,[(12,257)]),([1,2,3,4,6,8,49],42,14,[]),([1,2,3,4,6,8,72],43,13,[(73,2)]),([1,2,3,4,6,8,73],46,10,[(12,513),(72,2),(108,769)]),([1,2,3,4,6,8,98],42,14,[]),([1,2,3,4,6,12,24],43,13,[(8,257)]),([1,2,3,4,6,12,72],43,13,[(73,258)]),([1,2,3,4,6,12,73],46,10,[(8,513),(72,258),(108,1025)]),([1,2,3,4,6,49,73],42,14,[]),([1,2,3,4,6,73,76],42,14,[]),([1,2,3,4,6,73,108],46,10,[(8,769),(12,1025),(72,514)]),([1,2,3,4,8,49,98],42,14,[]),([1,2,3,4,8,73,108],42,14,[(6,769)]),([1,2,3,4,49,72,96],42,14,[]),([1,2,3,4,54,73,108],42,14,[(72,770)]),([1,2,3,6,12,73,108],43,13,[(4,1025)]),([1,2,3,6,36,73,108],42,14,[(72,260)]),([1,2,3,6,54,73,108],43,13,[(72,1026)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals143 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,73],2,2),([1,2,3,4,6,8,73,108],0,4),([1,2,3,4,6,12,73,108],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows143 : ℕ → List (List ℕ)
  | 1 => ledger143_1.map Prod.fst
  | 2 => ledger143_2.map Prod.fst
  | 3 => ledger143_3.map Prod.fst
  | 4 => ledger143_4.map Prod.fst
  | 5 => ledger143_5.map Prod.fst
  | 6 => ledger143_6.map Prod.fst
  | 7 => ledger143_7.map Prod.fst
  | 8 => terminals143.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse143_ok : InverseCheck 143 inverse143 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights143_ok : WeightCheck 143 inverse143 weights143 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal143_ok : (terminals143.all (checkSpecialTerminal 143)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers143_ok : ∀ n : Fin 9, ((rows143 n.val).all (checkSpecialMembers 143)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_1_0 : (((ledger143_1.drop 0).take 12).all (fastCheckPlan 143 1 inverse143 weights143 (rows143 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_1_ok : ledger143_1.all (fastCheckPlan 143 1 inverse143 weights143 (rows143 2)) = true := by
  conv_lhs => rw [show ledger143_1 = ((ledger143_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted143_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_2_0 : (((ledger143_2.drop 0).take 12).all (fastCheckPlan 143 2 inverse143 weights143 (rows143 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_2_ok : ledger143_2.all (fastCheckPlan 143 2 inverse143 weights143 (rows143 3)) = true := by
  conv_lhs => rw [show ledger143_2 = ((ledger143_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted143_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_3_0 : (((ledger143_3.drop 0).take 12).all (fastCheckPlan 143 3 inverse143 weights143 (rows143 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_3_1 : (((ledger143_3.drop 12).take 12).all (fastCheckPlan 143 3 inverse143 weights143 (rows143 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_3_2 : (((ledger143_3.drop 24).take 12).all (fastCheckPlan 143 3 inverse143 weights143 (rows143 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_3_ok : ledger143_3.all (fastCheckPlan 143 3 inverse143 weights143 (rows143 4)) = true := by
  conv_lhs => rw [show ledger143_3 = ((ledger143_3.drop 0).take 12) ++ ((ledger143_3.drop 12).take 12) ++ ((ledger143_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted143_3_0,accepted143_3_1,accepted143_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_4_0 : (((ledger143_4.drop 0).take 12).all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_4_1 : (((ledger143_4.drop 12).take 12).all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_4_2 : (((ledger143_4.drop 24).take 12).all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_4_3 : (((ledger143_4.drop 36).take 12).all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_4_4 : (((ledger143_4.drop 48).take 12).all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_4_5 : (((ledger143_4.drop 60).take 12).all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_4_ok : ledger143_4.all (fastCheckPlan 143 4 inverse143 weights143 (rows143 5)) = true := by
  conv_lhs => rw [show ledger143_4 = ((ledger143_4.drop 0).take 12) ++ ((ledger143_4.drop 12).take 12) ++ ((ledger143_4.drop 24).take 12) ++ ((ledger143_4.drop 36).take 12) ++ ((ledger143_4.drop 48).take 12) ++ ((ledger143_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted143_4_0,accepted143_4_1,accepted143_4_2,accepted143_4_3,accepted143_4_4,accepted143_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_0 : (((ledger143_5.drop 0).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_1 : (((ledger143_5.drop 12).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_2 : (((ledger143_5.drop 24).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_3 : (((ledger143_5.drop 36).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_4 : (((ledger143_5.drop 48).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_5 : (((ledger143_5.drop 60).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_6 : (((ledger143_5.drop 72).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_5_7 : (((ledger143_5.drop 84).take 12).all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_5_ok : ledger143_5.all (fastCheckPlan 143 5 inverse143 weights143 (rows143 6)) = true := by
  conv_lhs => rw [show ledger143_5 = ((ledger143_5.drop 0).take 12) ++ ((ledger143_5.drop 12).take 12) ++ ((ledger143_5.drop 24).take 12) ++ ((ledger143_5.drop 36).take 12) ++ ((ledger143_5.drop 48).take 12) ++ ((ledger143_5.drop 60).take 12) ++ ((ledger143_5.drop 72).take 12) ++ ((ledger143_5.drop 84).take 12) from rfl]
  simp only [List.all_append,accepted143_5_0,accepted143_5_1,accepted143_5_2,accepted143_5_3,accepted143_5_4,accepted143_5_5,accepted143_5_6,accepted143_5_7,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_6_0 : (((ledger143_6.drop 0).take 12).all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_6_1 : (((ledger143_6.drop 12).take 12).all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_6_2 : (((ledger143_6.drop 24).take 12).all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_6_3 : (((ledger143_6.drop 36).take 12).all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_6_4 : (((ledger143_6.drop 48).take 12).all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_6_5 : (((ledger143_6.drop 60).take 12).all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_6_ok : ledger143_6.all (fastCheckPlan 143 6 inverse143 weights143 (rows143 7)) = true := by
  conv_lhs => rw [show ledger143_6 = ((ledger143_6.drop 0).take 12) ++ ((ledger143_6.drop 12).take 12) ++ ((ledger143_6.drop 24).take 12) ++ ((ledger143_6.drop 36).take 12) ++ ((ledger143_6.drop 48).take 12) ++ ((ledger143_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted143_6_0,accepted143_6_1,accepted143_6_2,accepted143_6_3,accepted143_6_4,accepted143_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_7_0 : (((ledger143_7.drop 0).take 12).all (fastCheckPlan 143 7 inverse143 weights143 (rows143 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted143_7_1 : (((ledger143_7.drop 12).take 12).all (fastCheckPlan 143 7 inverse143 weights143 (rows143 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage143_7_ok : ledger143_7.all (fastCheckPlan 143 7 inverse143 weights143 (rows143 8)) = true := by
  conv_lhs => rw [show ledger143_7 = ((ledger143_7.drop 0).take 12) ++ ((ledger143_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted143_7_0,accepted143_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_1_ok (r : List ℕ) (hr : r ∈ rows143 1) :
    ∃ p t s, fastCheckPlan 143 1 inverse143 weights143 (rows143 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_2_ok (r : List ℕ) (hr : r ∈ rows143 2) :
    ∃ p t s, fastCheckPlan 143 2 inverse143 weights143 (rows143 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_3_ok (r : List ℕ) (hr : r ∈ rows143 3) :
    ∃ p t s, fastCheckPlan 143 3 inverse143 weights143 (rows143 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_4_ok (r : List ℕ) (hr : r ∈ rows143 4) :
    ∃ p t s, fastCheckPlan 143 4 inverse143 weights143 (rows143 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_5_ok (r : List ℕ) (hr : r ∈ rows143 5) :
    ∃ p t s, fastCheckPlan 143 5 inverse143 weights143 (rows143 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_6_ok (r : List ℕ) (hr : r ∈ rows143 6) :
    ∃ p t s, fastCheckPlan 143 6 inverse143 weights143 (rows143 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps143_7_ok (r : List ℕ) (hr : r ∈ rows143 7) :
    ∃ p t s, fastCheckPlan 143 7 inverse143 weights143 (rows143 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage143_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial143 : NumericSpecialCertificate 143 inverse143 weights143 rows143 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers143_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps143_1_ok r hr
    · exact steps143_2_ok r hr
    · exact steps143_3_ok r hr
    · exact steps143_4_ok r hr
    · exact steps143_5_ok r hr
    · exact steps143_6_ok r hr
    · exact steps143_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal143_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special143 (hc : (143:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 143 (coefUnits8 143 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 143) hc inverse143_ok weights143_ok certSpecial143⟩
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse187 : ℕ := 1595864891465562494826997763901556948254097437051337540250545483787998109100423881047508114223416185270104096448749488920759311543461262119985561394934082592781124979299125335291252204611586299745333204472555792728224726700910309918951894278368214286316949024206349315036900501472862898621185553265670675797359360211091702122530123814242115922531976289557334788280209141531294837161845913272047435775373043077100583434168753956169562079954838052798720
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights187 : ℕ := 89403462118999484418463767514291235505811759581319836395343050548953548862937915342578539462826802427768890008348455628392188871639210460360906951619774134036070010187044846611765059820924084088125154677628711756878124406131443121806244315512991539853737893659489727573260144243866547073653516540726337131328122158874865172876782049496539573748624272345453831510403323120124497863766470371311616
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(47,516),(63,769),(94,2),(95,831),(125,259),(126,1025),(141,1150)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(27,1537),(39,1793),(47,2049),(48,2305),(54,2561),(63,2817),(64,3073),(65,3329),(76,3585),(81,3841),(94,258),(95,4097),(96,4353),(97,4609),(108,4865),(113,5121),(125,5377),(126,5633),(127,5889),(141,6145),(142,6401),(150,6657)]),([1,3],2,4,[(2,1),(4,6913),(6,5501),(94,770),(95,2879),(141,7169)]),([1,4],2,4,[(2,257),(3,6913),(8,2095),(94,1282),(126,7309)]),([1,63],2,4,[(2,2817),(94,5634),(125,3),(126,4191)]),([1,126],2,4,[(2,5633),(4,7309),(63,4191),(65,6285),(94,3330),(125,6915)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(63,769),(94,1025),(95,1281),(126,1537),(141,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1118),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(24,3841),(27,4097),(29,4353),(32,4609),(39,4865),(47,5121),(48,5377),(54,5633),(63,5889),(64,6145),(65,6401),(67,6657),(76,6913),(78,7169),(81,7425),(94,2562),(95,7681),(96,7937),(97,8193),(108,8449),(113,8705),(117,8961),(125,9217),(126,9473),(127,9729),(128,9985),(130,10241),(134,10497),(141,10753),(142,11009),(150,11265),(152,11521),(156,11777),(162,12033)]),([1,2,5],6,6,[(4,2049),(94,2818),(96,12289)]),([1,2,6],7,5,[(3,257),(4,1118),(8,12545),(12,12801),(94,3074),(95,13057)]),([1,2,7],6,6,[(4,2305),(94,3330),(97,13313)]),([1,2,8],7,5,[(3,513),(4,2561),(6,12545),(16,13569),(65,13825),(94,3586),(126,14081)]),([1,2,27],6,6,[(4,4097),(54,13409),(94,5634)]),([1,2,39],6,6,[(4,4865),(94,7170),(113,14337)]),([1,2,47],7,5,[(4,5121),(63,14593),(94,2564),(95,14849),(117,13576),(125,15105),(141,15361)]),([1,2,48],6,6,[(4,5377),(94,7938),(96,14449)]),([1,2,54],6,6,[(4,5633),(27,13409),(94,8450),(108,15617)]),([1,2,63],8,4,[(3,769),(4,5889),(47,14593),(65,15873),(94,9474),(95,16129),(125,259),(126,1375)]),([1,2,64],6,6,[(4,6145),(94,9986)]),([1,2,65],7,5,[(4,6401),(8,13825),(63,15873),(94,10242),(126,16385),(130,16641)]),([1,2,76],6,6,[(4,6913),(94,11522)]),([1,2,81],6,6,[(4,7425),(94,12034)]),([1,2,95],8,4,[(3,1281),(4,7681),(6,13057),(47,14849),(63,16129),(94,2),(126,16897),(141,16510)]),([1,2,96],6,6,[(4,7937),(5,12289),(48,14449),(94,2050)]),([1,2,97],6,6,[(4,8193),(7,13313),(94,2306),(142,15670)]),([1,2,108],6,6,[(4,8449),(54,15617),(94,4354)]),([1,2,113],6,6,[(4,8705),(39,14337),(94,4866),(150,12384)]),([1,2,125],7,5,[(4,9217),(47,15105),(63,259),(94,5890),(126,17153),(156,12806)]),([1,2,126],8,4,[(3,1537),(4,9473),(8,14081),(63,1375),(65,16385),(94,6402),(95,16897),(125,17153)]),([1,2,127],6,6,[(4,9729),(94,6658)]),([1,2,141],7,5,[(3,1793),(4,10753),(47,15361),(94,7682),(95,16510),(164,16705)]),([1,2,142],6,6,[(4,11009),(94,8194),(97,15670)]),([1,2,150],6,6,[(4,11265),(94,8706),(113,12384)]),([1,3,4],6,6,[(2,1),(6,17277),(8,15407),(94,12546),(95,15935)]),([1,3,141],6,6,[(2,1793),(6,15229),(94,13058),(95,9598),(164,13889)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(63,1281),(65,1537),(94,1793),(95,2049),(96,2305),(97,2561),(126,2817),(141,3073)]),([1,2,3,6],15,5,[(4,257),(8,3329),(12,3585),(94,3841),(95,4097),(141,4353)]),([1,2,3,8],12,8,[(4,769),(6,3329),(95,4609)]),([1,2,3,63],12,8,[(4,1281),(94,5889),(95,6145),(126,6401)]),([1,2,3,94],15,5,[(4,1793),(6,3841),(47,5121),(63,5889),(95,258),(125,7169),(126,7425),(141,7681)]),([1,2,3,95],16,4,[(4,2049),(6,4097),(8,4609),(12,4865),(47,5377),(49,5633),(63,6145),(76,6657),(81,6913),(94,258),(96,7937),(97,8193),(98,6463),(126,8449),(141,8705),(164,8961)]),([1,2,3,126],12,8,[(4,2817),(63,6401),(94,7425),(95,8449)]),([1,2,3,141],13,7,[(4,3073),(6,4353),(94,7681),(95,8705)]),([1,2,4,5],13,7,[(3,1),(8,9217),(94,9473),(96,9729)]),([1,2,4,7],13,7,[(3,513),(8,9985),(94,10241),(97,10497)]),([1,2,4,8],17,3,[(3,769),(5,9217),(6,1886),(7,9985),(10,9566),(12,5167),(14,10334),(16,10753),(24,11009),(29,11265),(32,11521),(39,11777),(47,12033),(48,12289),(54,12545),(63,12801),(64,13057),(65,13313),(73,13569),(78,13825),(81,14081),(94,10754),(95,14337),(96,14593),(97,14849),(108,15105),(113,15361),(117,15617),(125,15873),(126,16129),(130,16385),(134,16641),(141,16897),(156,17153)]),([1,2,4,10],12,8,[(8,9566)]),([1,2,4,12],13,7,[(3,1025),(6,3934),(8,5167),(94,11010)]),([1,2,4,14],12,8,[(8,10334)]),([1,2,4,16],13,7,[(8,10753),(94,11522)]),([1,2,4,24],12,8,[(8,11009),(94,12290)]),([1,2,4,27],12,8,[(94,12546)]),([1,2,4,29],12,8,[(8,11265)]),([1,2,4,32],12,8,[(8,11521),(94,13058)]),([1,2,4,39],13,7,[(8,11777),(94,13826),(113,17409),(126,17665)]),([1,2,4,47],13,7,[(8,12033),(94,10756)]),([1,2,4,48],12,8,[(8,12289),(94,14594)]),([1,2,4,54],13,7,[(8,12545),(94,15106),(108,17921),(126,18177)]),([1,2,4,63],15,5,[(3,1281),(6,7262),(8,12801),(65,18433),(94,16130),(95,18689),(125,3587),(126,4191)]),([1,2,4,64],12,8,[(8,13057)]),([1,2,4,65],15,5,[(3,1537),(6,7518),(8,13313),(63,18433),(94,16386),(95,18945),(126,8845),(130,19201)]),([1,2,4,67],12,8,[(94,16642)]),([1,2,4,76],12,8,[]),([1,2,4,78],12,8,[(8,13825),(94,17154)]),([1,2,4,81],12,8,[(8,14081)]),([1,2,4,95],15,5,[(3,2049),(6,7774),(8,14337),(63,18689),(65,18945),(94,770),(126,19457),(141,19713)]),([1,2,4,96],13,7,[(3,2305),(5,9729),(8,14593),(94,9218)]),([1,2,4,97],13,7,[(3,2561),(7,10497),(8,14849),(94,9986)]),([1,2,4,108],13,7,[(8,15105),(54,17921),(94,11266),(126,19969)]),([1,2,4,113],13,7,[(8,15361),(39,17409),(94,11778),(126,20225)]),([1,2,4,117],12,8,[(8,15617),(94,12034)]),([1,2,4,125],13,7,[(8,15873),(63,3587),(94,12802),(126,20481)]),([1,2,4,126],16,4,[(3,2817),(6,5982),(8,16129),(39,17665),(54,18177),(63,4191),(65,8845),(94,13314),(95,19457),(108,19969),(113,20225),(125,20481),(130,20737)]),([1,2,4,127],12,8,[]),([1,2,4,128],12,8,[]),([1,2,4,130],13,7,[(8,16385),(65,19201),(94,13570),(126,20737)]),([1,2,4,134],12,8,[(8,16641),(94,14082)]),([1,2,4,141],13,7,[(3,3073),(8,16897),(94,14338),(95,19713)]),([1,2,4,142],12,8,[(94,14850)]),([1,2,4,150],12,8,[(94,15362)]),([1,2,4,152],12,8,[(94,15618)]),([1,2,4,156],12,8,[(8,17153),(94,15874)]),([1,2,4,162],12,8,[]),([1,2,5,96],12,8,[(4,9729),(48,17521)]),([1,2,6,8],12,8,[(3,3329),(4,1886)]),([1,2,6,12],12,8,[(3,3585),(4,3934)]),([1,2,6,95],13,7,[(3,4097),(4,7774),(94,1026),(141,20993)]),([1,2,7,97],12,8,[(4,10497),(142,17974)]),([1,2,8,16],12,8,[(4,10753)]),([1,2,8,65],12,8,[(4,13313),(126,21133)]),([1,2,8,126],12,8,[(4,16129),(63,4959),(65,21133)]),([1,2,39,113],12,8,[(4,17409),(150,9824)]),([1,2,47,63],12,8,[(94,13316),(125,4355),(126,9055)]),([1,2,47,95],12,8,[(3,5377),(94,1794),(141,21249)]),([1,2,47,125],12,8,[(63,4355),(94,16132)]),([1,2,47,141],12,8,[(94,772),(95,21249)]),([1,2,54,108],12,8,[(4,17921),(27,10593)]),([1,2,63,65],13,7,[(4,18433),(94,20738),(125,3331),(126,2143)]),([1,2,63,95],12,8,[(3,6145),(4,18689),(94,2818),(126,5727)]),([1,2,65,126],15,5,[(4,8845),(8,21133),(63,2143),(94,19202),(125,21389),(130,19853)]),([1,2,65,130],12,8,[(4,19201),(126,19853)]),([1,2,95,126],12,8,[(3,8449),(4,19457),(63,5727),(94,1538)]),([1,2,125,126],13,7,[(4,20481),(63,259),(65,21389),(94,18434)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(24,1025),(63,1281),(65,1537),(94,1793),(95,2049),(126,2305),(141,2561)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,2817),(16,3073),(65,3329),(94,3585),(95,3841),(126,4097)]),([1,2,3,4,12],21,9,[(6,769),(8,2817),(94,4353),(95,4609)]),([1,2,3,4,63],21,9,[(6,1281),(94,5121),(95,5377),(126,5633)]),([1,2,3,4,65],21,9,[(6,1537),(8,3329),(95,5889),(126,6145)]),([1,2,3,4,94],24,6,[(6,1793),(8,3585),(12,4353),(47,4865),(63,5121),(95,514),(126,6401),(141,6657)]),([1,2,3,4,95],25,5,[(6,2049),(8,3841),(12,4609),(63,5377),(65,5889),(94,514),(96,6913),(97,7169),(126,7425),(141,7681)]),([1,2,3,4,96],20,10,[(95,6913)]),([1,2,3,4,97],20,10,[(95,7169)]),([1,2,3,4,126],22,8,[(6,2305),(8,4097),(63,5633),(65,6145),(94,6401),(95,7425)]),([1,2,3,4,141],21,9,[(6,2561),(94,6657),(95,7681)]),([1,2,3,6,8],21,9,[(4,513),(12,7937),(95,8193)]),([1,2,3,6,12],22,8,[(4,769),(8,7937),(24,8705),(94,8961),(95,9217)]),([1,2,3,6,94],22,8,[(4,1793),(12,8961),(47,9473),(95,770),(141,10753)]),([1,2,3,6,95],25,5,[(4,2049),(8,8193),(9,8449),(12,9217),(47,9729),(49,9985),(76,10241),(81,10497),(94,770),(98,5695),(141,11009)]),([1,2,3,6,141],21,9,[(4,2561),(94,10753),(95,11009)]),([1,2,3,8,95],20,10,[(4,3841),(6,8193)]),([1,2,3,12,95],20,10,[(4,4609),(6,9217),(94,1026)]),([1,2,3,47,94],22,8,[(4,4865),(6,9473),(95,1794),(117,11265),(141,2820)]),([1,2,3,47,95],20,10,[(6,9729),(94,1794),(141,11521)]),([1,2,3,49,95],20,10,[(6,9985),(141,6270)]),([1,2,3,63,94],21,9,[(4,5121),(95,2306),(125,8451),(126,11777)]),([1,2,3,63,95],20,10,[(4,5377),(94,2306)]),([1,2,3,63,126],20,10,[(4,5633),(94,11777)]),([1,2,3,76,95],20,10,[(6,10241),(141,12033)]),([1,2,3,81,95],20,10,[(6,10497),(141,12289)]),([1,2,3,94,125],20,10,[(63,8451),(95,1282)]),([1,2,3,94,126],20,10,[(4,6401),(63,11777),(95,1538)]),([1,2,3,94,141],22,8,[(4,6657),(6,10753),(47,2820),(95,2050),(164,12545)]),([1,2,3,95,96],20,10,[(4,6913),(94,2)]),([1,2,3,95,97],20,10,[(4,7169),(94,258)]),([1,2,3,95,126],20,10,[(4,7425),(94,1538)]),([1,2,3,95,141],25,5,[(4,7681),(6,11009),(47,11521),(49,6270),(76,12033),(81,12289),(94,2050),(98,11839),(118,12801),(164,13057)]),([1,2,3,95,164],20,10,[(94,2562),(141,13057)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,94],20,10,[]),([1,2,4,5,96],20,10,[]),([1,2,4,7,8],21,9,[]),([1,2,4,7,94],20,10,[]),([1,2,4,7,97],20,10,[]),([1,2,4,8,16],24,6,[(3,3073),(6,3678),(12,4911),(24,11381),(32,13313),(63,13569),(65,13825),(94,13314),(126,14081),(130,14337)]),([1,2,4,8,24],21,9,[(6,4446),(12,9519),(16,11381)]),([1,2,4,8,29],20,10,[]),([1,2,4,8,32],21,9,[(16,13313)]),([1,2,4,8,39],21,9,[]),([1,2,4,8,47],21,9,[(94,13316)]),([1,2,4,8,48],20,10,[]),([1,2,4,8,54],20,10,[]),([1,2,4,8,63],22,8,[(16,13569),(65,14593),(94,14082),(125,8707),(126,9311)]),([1,2,4,8,64],20,10,[]),([1,2,4,8,65],24,6,[(3,3329),(6,6494),(16,13825),(63,14593),(94,14338),(126,11149),(130,13220)]),([1,2,4,8,73],20,10,[]),([1,2,4,8,78],20,10,[]),([1,2,4,8,81],20,10,[]),([1,2,4,8,95],22,8,[(3,3841),(6,6750),(94,3074)]),([1,2,4,8,96],20,10,[]),([1,2,4,8,97],20,10,[]),([1,2,4,8,108],21,9,[]),([1,2,4,8,113],20,10,[]),([1,2,4,8,117],20,10,[]),([1,2,4,8,125],21,9,[(63,8707),(94,13570),(126,14849)]),([1,2,4,8,126],24,6,[(3,4097),(6,5214),(16,14081),(63,9311),(65,11149),(94,13826),(125,14849),(130,15105)]),([1,2,4,8,130],22,8,[(16,14337),(65,13220),(126,15105)]),([1,2,4,8,134],20,10,[]),([1,2,4,8,141],20,10,[]),([1,2,4,8,156],20,10,[]),([1,2,4,39,113],20,10,[]),([1,2,4,39,126],20,10,[(65,12173)]),([1,2,4,54,108],20,10,[]),([1,2,4,54,126],20,10,[(63,10591)]),([1,2,4,63,65],22,8,[(8,14593),(94,15106),(125,7939),(126,2143),(130,15361)]),([1,2,4,63,95],20,10,[(3,5377),(94,4098),(126,10079)]),([1,2,4,65,95],20,10,[(3,5889),(126,12941)]),([1,2,4,65,130],22,8,[(8,13220),(63,15361),(126,7821)]),([1,2,4,95,126],21,9,[(3,7425),(63,10079),(65,12941),(94,3330)]),([1,2,4,95,141],22,8,[(3,7681),(6,12638),(94,3842)]),([1,2,4,108,126],20,10,[(65,12429)]),([1,2,4,113,126],20,10,[(63,10335)]),([1,2,4,125,126],21,9,[(8,14849),(63,771),(65,11661),(94,14594)]),([1,2,4,126,130],21,9,[(8,15105),(63,8287),(65,7821)]),([1,2,6,95,141],21,9,[(3,11009),(4,12638),(94,4610)]),([1,2,47,95,141],21,9,[(3,11521),(94,516),(164,15425)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(24,513),(65,769),(94,1025),(95,1281),(126,1537)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1793),(94,2049),(95,2305)]),([1,2,3,4,6,24],30,12,[(8,513),(12,1793)]),([1,2,3,4,6,63],30,12,[]),([1,2,3,4,6,65],30,12,[(8,769)]),([1,2,3,4,6,94],33,9,[(8,1025),(12,2049),(95,2)]),([1,2,3,4,6,95],36,6,[(8,1281),(12,2305),(94,2),(98,2561),(126,2817),(141,3073)]),([1,2,3,4,6,126],31,11,[(8,1537),(95,2817)]),([1,2,3,4,6,141],31,11,[(95,3073)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],31,11,[(6,257)]),([1,2,3,4,8,65],31,11,[(6,769),(126,3329)]),([1,2,3,4,8,94],32,10,[(6,1025),(95,258)]),([1,2,3,4,8,95],33,9,[(6,1281),(94,258),(141,3585)]),([1,2,3,4,8,126],31,11,[(6,1537),(65,3329)]),([1,2,3,4,12,94],30,12,[(6,2049),(95,514)]),([1,2,3,4,12,95],31,11,[(6,2305),(94,514)]),([1,2,3,4,47,94],31,11,[(95,1026)]),([1,2,3,4,63,94],31,11,[(95,1538),(126,3841)]),([1,2,3,4,63,95],30,12,[(94,1538)]),([1,2,3,4,63,126],31,11,[(65,2655),(94,3841)]),([1,2,3,4,65,95],30,12,[]),([1,2,3,4,65,126],31,11,[(8,3329),(63,2655)]),([1,2,3,4,94,126],31,11,[(63,3841),(95,770)]),([1,2,3,4,94,141],31,11,[(95,1282)]),([1,2,3,4,95,96],30,12,[]),([1,2,3,4,95,97],30,12,[]),([1,2,3,4,95,126],31,11,[(6,2817),(94,770)]),([1,2,3,4,95,141],34,8,[(6,3073),(8,3585),(94,1282),(164,4097)]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,95],31,11,[(4,1281)]),([1,2,3,6,9,95],30,12,[]),([1,2,3,6,12,24],30,12,[(4,1793)]),([1,2,3,6,12,94],30,12,[(4,2049),(95,1794)]),([1,2,3,6,12,95],33,9,[(4,2305),(94,1794),(141,4353)]),([1,2,3,6,47,94],30,12,[(95,2050)]),([1,2,3,6,47,95],30,12,[(94,2050),(141,4609)]),([1,2,3,6,49,95],30,12,[(141,3454)]),([1,2,3,6,76,95],30,12,[]),([1,2,3,6,81,95],30,12,[]),([1,2,3,6,94,141],30,12,[(95,2306)]),([1,2,3,6,95,141],35,7,[(4,3073),(12,4353),(47,4609),(49,3454),(94,2306),(98,3903),(164,4865)]),([1,2,3,47,94,117],30,12,[]),([1,2,3,47,95,141],31,11,[(6,4609),(94,4)]),([1,2,3,63,94,126],30,12,[(4,3841)]),([1,2,3,76,95,141],30,12,[]),([1,2,3,81,95,141],30,12,[]),([1,2,3,94,141,164],30,12,[(95,3074)]),([1,2,3,95,118,141],30,12,[]),([1,2,3,95,141,164],33,9,[(4,4097),(6,4865),(94,3074)]),([1,2,4,8,16,32],32,10,[]),([1,2,4,8,16,63],30,12,[]),([1,2,4,8,16,65],32,10,[(126,4493),(130,5028)]),([1,2,4,8,16,126],31,11,[(65,4493)]),([1,2,4,8,16,130],31,11,[(65,5028)]),([1,2,4,8,63,65],31,11,[(126,2399)]),([1,2,4,8,125,126],30,12,[(63,1795),(65,4749)]),([1,2,4,8,126,130],31,11,[(65,3213)]),([1,2,4,63,65,130],30,12,[(126,1375)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger187_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(95,513)]),([1,2,3,4,6,8,16],43,13,[(12,1)]),([1,2,3,4,6,8,24],42,14,[(12,257)]),([1,2,3,4,6,8,65],42,14,[]),([1,2,3,4,6,8,94],43,13,[(95,2)]),([1,2,3,4,6,8,95],46,10,[(12,513),(94,2),(141,769)]),([1,2,3,4,6,8,126],42,14,[]),([1,2,3,4,6,12,24],43,13,[(8,257)]),([1,2,3,4,6,12,94],43,13,[(95,258)]),([1,2,3,4,6,12,95],46,10,[(8,513),(94,258),(141,1025)]),([1,2,3,4,6,95,98],42,14,[]),([1,2,3,4,6,95,126],42,14,[]),([1,2,3,4,6,95,141],46,10,[(8,769),(12,1025),(94,514)]),([1,2,3,4,8,65,126],42,14,[]),([1,2,3,4,8,95,141],42,14,[(6,769)]),([1,2,3,4,63,94,126],42,14,[]),([1,2,3,4,95,141,164],42,14,[(94,770)]),([1,2,3,6,12,95,141],43,13,[(4,1025)]),([1,2,3,6,47,95,141],42,14,[(94,260)]),([1,2,3,6,95,141,164],43,13,[(94,1026)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals187 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,95],2,2),([1,2,3,4,6,8,95,141],0,4),([1,2,3,4,6,12,95,141],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows187 : ℕ → List (List ℕ)
  | 1 => ledger187_1.map Prod.fst
  | 2 => ledger187_2.map Prod.fst
  | 3 => ledger187_3.map Prod.fst
  | 4 => ledger187_4.map Prod.fst
  | 5 => ledger187_5.map Prod.fst
  | 6 => ledger187_6.map Prod.fst
  | 7 => ledger187_7.map Prod.fst
  | 8 => terminals187.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse187_ok : InverseCheck 187 inverse187 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights187_ok : WeightCheck 187 inverse187 weights187 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal187_ok : (terminals187.all (checkSpecialTerminal 187)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers187_ok : ∀ n : Fin 9, ((rows187 n.val).all (checkSpecialMembers 187)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_1_0 : (((ledger187_1.drop 0).take 12).all (fastCheckPlan 187 1 inverse187 weights187 (rows187 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_1_ok : ledger187_1.all (fastCheckPlan 187 1 inverse187 weights187 (rows187 2)) = true := by
  conv_lhs => rw [show ledger187_1 = ((ledger187_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted187_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_2_0 : (((ledger187_2.drop 0).take 12).all (fastCheckPlan 187 2 inverse187 weights187 (rows187 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_2_ok : ledger187_2.all (fastCheckPlan 187 2 inverse187 weights187 (rows187 3)) = true := by
  conv_lhs => rw [show ledger187_2 = ((ledger187_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted187_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_3_0 : (((ledger187_3.drop 0).take 12).all (fastCheckPlan 187 3 inverse187 weights187 (rows187 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_3_1 : (((ledger187_3.drop 12).take 12).all (fastCheckPlan 187 3 inverse187 weights187 (rows187 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_3_2 : (((ledger187_3.drop 24).take 12).all (fastCheckPlan 187 3 inverse187 weights187 (rows187 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_3_ok : ledger187_3.all (fastCheckPlan 187 3 inverse187 weights187 (rows187 4)) = true := by
  conv_lhs => rw [show ledger187_3 = ((ledger187_3.drop 0).take 12) ++ ((ledger187_3.drop 12).take 12) ++ ((ledger187_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted187_3_0,accepted187_3_1,accepted187_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_4_0 : (((ledger187_4.drop 0).take 12).all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_4_1 : (((ledger187_4.drop 12).take 12).all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_4_2 : (((ledger187_4.drop 24).take 12).all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_4_3 : (((ledger187_4.drop 36).take 12).all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_4_4 : (((ledger187_4.drop 48).take 12).all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_4_5 : (((ledger187_4.drop 60).take 12).all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_4_ok : ledger187_4.all (fastCheckPlan 187 4 inverse187 weights187 (rows187 5)) = true := by
  conv_lhs => rw [show ledger187_4 = ((ledger187_4.drop 0).take 12) ++ ((ledger187_4.drop 12).take 12) ++ ((ledger187_4.drop 24).take 12) ++ ((ledger187_4.drop 36).take 12) ++ ((ledger187_4.drop 48).take 12) ++ ((ledger187_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted187_4_0,accepted187_4_1,accepted187_4_2,accepted187_4_3,accepted187_4_4,accepted187_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_0 : (((ledger187_5.drop 0).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_1 : (((ledger187_5.drop 12).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_2 : (((ledger187_5.drop 24).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_3 : (((ledger187_5.drop 36).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_4 : (((ledger187_5.drop 48).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_5 : (((ledger187_5.drop 60).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_5_6 : (((ledger187_5.drop 72).take 12).all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_5_ok : ledger187_5.all (fastCheckPlan 187 5 inverse187 weights187 (rows187 6)) = true := by
  conv_lhs => rw [show ledger187_5 = ((ledger187_5.drop 0).take 12) ++ ((ledger187_5.drop 12).take 12) ++ ((ledger187_5.drop 24).take 12) ++ ((ledger187_5.drop 36).take 12) ++ ((ledger187_5.drop 48).take 12) ++ ((ledger187_5.drop 60).take 12) ++ ((ledger187_5.drop 72).take 12) from rfl]
  simp only [List.all_append,accepted187_5_0,accepted187_5_1,accepted187_5_2,accepted187_5_3,accepted187_5_4,accepted187_5_5,accepted187_5_6,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_6_0 : (((ledger187_6.drop 0).take 12).all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_6_1 : (((ledger187_6.drop 12).take 12).all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_6_2 : (((ledger187_6.drop 24).take 12).all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_6_3 : (((ledger187_6.drop 36).take 12).all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_6_4 : (((ledger187_6.drop 48).take 12).all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_6_5 : (((ledger187_6.drop 60).take 12).all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_6_ok : ledger187_6.all (fastCheckPlan 187 6 inverse187 weights187 (rows187 7)) = true := by
  conv_lhs => rw [show ledger187_6 = ((ledger187_6.drop 0).take 12) ++ ((ledger187_6.drop 12).take 12) ++ ((ledger187_6.drop 24).take 12) ++ ((ledger187_6.drop 36).take 12) ++ ((ledger187_6.drop 48).take 12) ++ ((ledger187_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted187_6_0,accepted187_6_1,accepted187_6_2,accepted187_6_3,accepted187_6_4,accepted187_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_7_0 : (((ledger187_7.drop 0).take 12).all (fastCheckPlan 187 7 inverse187 weights187 (rows187 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted187_7_1 : (((ledger187_7.drop 12).take 12).all (fastCheckPlan 187 7 inverse187 weights187 (rows187 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage187_7_ok : ledger187_7.all (fastCheckPlan 187 7 inverse187 weights187 (rows187 8)) = true := by
  conv_lhs => rw [show ledger187_7 = ((ledger187_7.drop 0).take 12) ++ ((ledger187_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted187_7_0,accepted187_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_1_ok (r : List ℕ) (hr : r ∈ rows187 1) :
    ∃ p t s, fastCheckPlan 187 1 inverse187 weights187 (rows187 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_2_ok (r : List ℕ) (hr : r ∈ rows187 2) :
    ∃ p t s, fastCheckPlan 187 2 inverse187 weights187 (rows187 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_3_ok (r : List ℕ) (hr : r ∈ rows187 3) :
    ∃ p t s, fastCheckPlan 187 3 inverse187 weights187 (rows187 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_4_ok (r : List ℕ) (hr : r ∈ rows187 4) :
    ∃ p t s, fastCheckPlan 187 4 inverse187 weights187 (rows187 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_5_ok (r : List ℕ) (hr : r ∈ rows187 5) :
    ∃ p t s, fastCheckPlan 187 5 inverse187 weights187 (rows187 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_6_ok (r : List ℕ) (hr : r ∈ rows187 6) :
    ∃ p t s, fastCheckPlan 187 6 inverse187 weights187 (rows187 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps187_7_ok (r : List ℕ) (hr : r ∈ rows187 7) :
    ∃ p t s, fastCheckPlan 187 7 inverse187 weights187 (rows187 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage187_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial187 : NumericSpecialCertificate 187 inverse187 weights187 rows187 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers187_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps187_1_ok r hr
    · exact steps187_2_ok r hr
    · exact steps187_3_ok r hr
    · exact steps187_4_ok r hr
    · exact steps187_5_ok r hr
    · exact steps187_6_ok r hr
    · exact steps187_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal187_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special187 (hc : (187:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 187 (coefUnits8 187 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 187) hc inverse187_ok weights187_ok certSpecial187⟩
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse209 : ℕ := 170933801133366986541718751787013334261889700626464599123554891622363687500575859930008264632616746555542506955195704589582027255106192923882630590960778142427948034094983051297116904814088844660257667157990587968489408758651816096130739757739800838839786535936931932138079357788324326144629665361519592119648572385019304661003906695408931930666210393945325901321598263061882719086509750441690909814605718488800349889601220025810034707818528146288038753081177345655456436104375925775990077686880540360960
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights209 : ℕ := 510403540117066796793409298858951492013185361924963048394039047837368814322073296644260390144891989666091330220554549764033376927335447866480103212231112528914049733508281089906329182622281109126852946870206629189360597965359809752714353747395416026971522757886501829613943756189102621137254053598022701493411067814778415520496422872234259930495090069163170288875241429544903427498259939557035471859639635949080642120904197431895248802676736
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(53,769),(70,259),(71,821),(105,2),(106,1025),(140,1130),(157,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(31,1537),(43,1793),(53,2049),(54,2305),(60,2561),(70,2817),(71,3073),(72,3329),(84,3585),(105,258),(106,3841),(107,4097),(108,4353),(120,4609),(127,4865),(140,5121),(141,5377),(142,5633),(157,5889),(158,6145),(168,6401),(180,6657)]),([1,3],2,4,[(2,1),(4,6913),(6,2886),(53,7169),(105,770),(106,5260)]),([1,4],2,4,[(2,257),(3,6913),(8,6045),(71,7221),(105,1282)]),([1,53],2,4,[(2,2049),(3,7169),(105,3842),(106,3143),(131,5774),(157,6916)]),([1,106],2,4,[(2,3841),(3,5260),(53,3143),(105,2)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(53,769),(71,1025),(105,1281),(106,1537),(140,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1385),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(31,3841),(43,4097),(45,4353),(53,4609),(54,4865),(60,5121),(62,5377),(70,5633),(71,5889),(72,6145),(73,6401),(75,6657),(79,6913),(84,7169),(86,7425),(90,7681),(105,2562),(106,7937),(107,8193),(108,8449),(120,8705),(127,8961),(131,9217),(140,9473),(141,9729),(142,9985),(144,10241),(150,10497),(151,10753),(157,11009),(158,11265),(168,11521),(180,11777)]),([1,2,5],6,6,[(4,2049),(105,2818),(107,12033)]),([1,2,6],7,5,[(3,257),(4,1385),(8,12289),(12,12545),(105,3074),(106,12801)]),([1,2,7],6,6,[(4,2305),(105,3330),(108,13057)]),([1,2,8],7,5,[(3,513),(4,2561),(6,12289),(16,13313),(71,13569),(105,3586),(142,13825)]),([1,2,31],6,6,[(4,3841),(105,5378),(120,14081)]),([1,2,43],6,6,[(4,4097),(105,7426)]),([1,2,53],7,5,[(3,769),(4,4609),(105,7938),(106,14337),(131,14593),(157,14849)]),([1,2,54],6,6,[(4,4865),(105,8450),(108,14200)]),([1,2,60],6,6,[(4,5121),(105,8706),(120,13164)]),([1,2,70],7,5,[(4,5633),(35,12550),(71,15105),(105,9474),(140,259),(157,15361)]),([1,2,71],8,4,[(3,1025),(4,5889),(8,13569),(70,15105),(105,9986),(106,15617),(140,1642),(142,14389)]),([1,2,72],6,6,[(4,6145),(105,10242)]),([1,2,84],6,6,[(4,7169),(105,11522),(168,12139)]),([1,2,106],8,4,[(3,1537),(4,7937),(6,12801),(53,14337),(71,15617),(105,2),(140,15873),(157,16129)]),([1,2,107],6,6,[(4,8193),(5,12033),(105,2050),(158,16385)]),([1,2,108],6,6,[(4,8449),(7,13057),(54,14200),(105,2306)]),([1,2,120],6,6,[(4,8705),(31,14081),(60,13164),(105,3842)]),([1,2,127],6,6,[(4,8961),(105,4354),(168,16542)]),([1,2,140],8,4,[(3,1793),(4,9473),(70,259),(71,1642),(105,5890),(106,15873),(142,16641),(157,16897)]),([1,2,141],6,6,[(4,9729),(105,6402)]),([1,2,142],7,5,[(4,9985),(8,13825),(71,14389),(75,14723),(105,6658),(140,16641)]),([1,2,157],7,5,[(4,11009),(53,14849),(70,15361),(105,2564),(106,16129),(140,16897),(183,13320)]),([1,2,158],6,6,[(4,11265),(105,8194),(107,16385)]),([1,2,168],6,6,[(4,11521),(84,12139),(105,8962),(127,16542)]),([1,2,180],6,6,[(4,11777),(105,10754)]),([1,3,4],6,6,[(2,1),(6,15174),(8,15005),(105,12290),(106,16780)]),([1,3,53],6,6,[(2,769),(6,15430),(105,12802),(106,5959),(131,13966)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(53,1281),(71,1537),(105,1793),(106,2049),(107,2305),(108,2561),(140,2817),(142,3073)]),([1,2,3,6],15,5,[(4,257),(8,3329),(12,3585),(53,3841),(105,4097),(106,4353)]),([1,2,3,8],12,8,[(4,769),(6,3329),(106,4609)]),([1,2,3,53],13,7,[(4,1281),(6,3841),(105,5377),(106,5633)]),([1,2,3,71],12,8,[(4,1537),(105,6145),(106,6401),(140,6657)]),([1,2,3,105],15,5,[(4,1793),(6,4097),(53,5377),(70,5889),(71,6145),(106,258),(140,6913),(157,7169)]),([1,2,3,106],16,4,[(4,2049),(6,4353),(8,4609),(12,4865),(43,5121),(53,5633),(71,6401),(105,258),(107,7425),(108,7681),(109,6796),(131,7937),(140,8193),(157,8449),(159,8705),(180,8961)]),([1,2,3,140],12,8,[(4,2817),(71,6657),(105,6913),(106,8193)]),([1,2,4,5],13,7,[(3,1),(8,9217),(105,9473),(107,9729)]),([1,2,4,7],13,7,[(3,513),(8,9985),(105,10241),(108,10497)]),([1,2,4,8],17,3,[(3,769),(5,9217),(6,1897),(7,9985),(10,9577),(12,7325),(14,10345),(16,10753),(24,11009),(31,11265),(32,11521),(45,11777),(53,12033),(62,12289),(70,12545),(71,12801),(75,13057),(79,13313),(90,13569),(105,10754),(106,13825),(107,14081),(108,14337),(120,14593),(127,14849),(140,15105),(142,15361),(150,15617),(157,15873),(158,16129),(168,16385),(180,16641)]),([1,2,4,10],12,8,[(8,9577)]),([1,2,4,12],13,7,[(3,1025),(6,4201),(8,7325),(105,11010)]),([1,2,4,14],12,8,[(8,10345)]),([1,2,4,16],13,7,[(8,10753),(105,11522)]),([1,2,4,31],13,7,[(8,11265),(71,16897),(105,12290),(120,17153)]),([1,2,4,43],12,8,[]),([1,2,4,45],12,8,[(8,11777),(105,13570)]),([1,2,4,53],13,7,[(3,1281),(8,12033),(105,13826),(106,17409)]),([1,2,4,54],12,8,[(105,14338)]),([1,2,4,60],12,8,[(105,14594)]),([1,2,4,62],12,8,[(8,12289)]),([1,2,4,70],13,7,[(8,12545),(71,17665),(105,15106),(140,3587)]),([1,2,4,71],16,4,[(3,1537),(6,7017),(8,12801),(31,16897),(70,17665),(75,17921),(105,15362),(106,18177),(120,18433),(127,18689),(140,4458),(142,5685),(168,18945)]),([1,2,4,72],12,8,[]),([1,2,4,73],12,8,[]),([1,2,4,75],13,7,[(8,13057),(71,17921),(105,15618),(142,19201)]),([1,2,4,79],12,8,[(8,13313),(105,16130)]),([1,2,4,84],12,8,[(105,16386)]),([1,2,4,86],12,8,[]),([1,2,4,90],12,8,[(8,13569),(105,16642)]),([1,2,4,106],15,5,[(3,2049),(6,5481),(8,13825),(53,17409),(71,18177),(105,770),(140,19457),(142,19713)]),([1,2,4,107],13,7,[(3,2305),(5,9729),(8,14081),(105,9218)]),([1,2,4,108],13,7,[(3,2561),(7,10497),(8,14337),(105,9986)]),([1,2,4,120],13,7,[(8,14593),(31,17153),(71,18433),(105,11266)]),([1,2,4,127],13,7,[(8,14849),(71,18689),(105,11778),(168,19969)]),([1,2,4,131],12,8,[(105,12034)]),([1,2,4,140],15,5,[(3,2817),(6,5993),(8,15105),(70,3587),(71,4458),(105,12802),(106,19457),(142,20225)]),([1,2,4,141],12,8,[]),([1,2,4,142],15,5,[(3,3073),(6,6249),(8,15361),(71,5685),(75,19201),(105,13058),(106,19713),(140,20225)]),([1,2,4,144],12,8,[(105,13314)]),([1,2,4,150],12,8,[(8,15617)]),([1,2,4,151],12,8,[]),([1,2,4,157],13,7,[(8,15873),(105,10756)]),([1,2,4,158],12,8,[(8,16129),(105,14082)]),([1,2,4,168],13,7,[(8,16385),(71,18945),(105,14850),(127,19969)]),([1,2,4,180],12,8,[(8,16641)]),([1,2,5,107],12,8,[(4,9729),(158,20136)]),([1,2,6,8],12,8,[(3,3329),(4,1897)]),([1,2,6,12],12,8,[(3,3585),(4,4201)]),([1,2,6,106],13,7,[(3,4353),(4,5481),(53,20481),(105,1026)]),([1,2,7,108],12,8,[(4,10497),(54,17272)]),([1,2,8,16],12,8,[(4,10753)]),([1,2,8,71],12,8,[(4,12801),(140,4970),(142,20533)]),([1,2,8,142],12,8,[(4,15361),(71,20533)]),([1,2,31,120],12,8,[(4,17153),(60,10604)]),([1,2,53,106],15,5,[(3,5633),(4,17409),(6,20481),(105,2050),(131,19342),(157,20737)]),([1,2,53,131],12,8,[(105,17410),(106,19342)]),([1,2,53,157],12,8,[(105,772),(106,20737)]),([1,2,70,71],13,7,[(4,17665),(105,20226),(140,259),(142,20789)]),([1,2,70,157],12,8,[(105,12804),(140,3843)]),([1,2,71,106],12,8,[(3,6401),(4,18177),(105,3074),(140,8810)]),([1,2,106,140],12,8,[(3,8193),(4,19457),(71,8810),(105,1538)]),([1,2,106,157],12,8,[(3,8449),(53,20737),(105,1794)]),([1,2,107,158],12,8,[(5,20136),(105,9730)]),([1,2,140,142],13,7,[(4,20225),(70,3331),(71,2154),(105,17922)]),([1,2,140,157],12,8,[(70,3843),(71,8042),(105,15364)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(53,1025),(71,1281),(105,1537),(106,1793),(140,2049),(142,2305)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,2561),(16,2817),(53,3073),(71,3329),(105,3585),(106,3841),(142,4097)]),([1,2,3,4,12],21,9,[(6,769),(8,2561),(106,4353)]),([1,2,3,4,53],21,9,[(6,1025),(8,3073),(105,4609),(106,4865)]),([1,2,3,4,71],22,8,[(6,1281),(8,3329),(105,5121),(106,5377),(140,5633),(142,5889)]),([1,2,3,4,105],24,6,[(6,1537),(8,3585),(53,4609),(71,5121),(106,514),(140,6145),(157,6401)]),([1,2,3,4,106],25,5,[(6,1793),(8,3841),(12,4353),(53,4865),(71,5377),(105,514),(107,6657),(108,6913),(131,7169),(140,7425),(142,7681)]),([1,2,3,4,107],20,10,[(106,6657)]),([1,2,3,4,108],20,10,[(106,6913)]),([1,2,3,4,140],21,9,[(6,2049),(71,5633),(105,6145),(106,7425)]),([1,2,3,4,142],21,9,[(6,2305),(8,4097),(71,5889),(106,7681)]),([1,2,3,6,8],21,9,[(4,513),(12,7937),(106,8193)]),([1,2,3,6,12],22,8,[(4,769),(8,7937),(106,8705)]),([1,2,3,6,53],21,9,[(4,1025),(105,9217),(106,9473)]),([1,2,3,6,105],22,8,[(4,1537),(53,9217),(106,770)]),([1,2,3,6,106],25,5,[(4,1793),(8,8193),(9,8449),(12,8705),(43,8961),(53,9473),(105,770),(109,5772),(159,9729),(180,9985)]),([1,2,3,8,106],20,10,[(4,3841),(6,8193),(53,10241)]),([1,2,3,12,106],20,10,[(4,4353),(6,8705)]),([1,2,3,43,106],20,10,[(6,8961),(53,10497)]),([1,2,3,53,105],22,8,[(4,4609),(6,9217),(106,1794),(131,10753),(157,2564)]),([1,2,3,53,106],25,5,[(4,4865),(6,9473),(8,10241),(43,10497),(105,1794),(109,11009),(131,11265),(157,11521),(159,5959),(180,11777),(184,12033)]),([1,2,3,70,105],20,10,[(106,2050),(140,8451)]),([1,2,3,71,105],20,10,[(4,5121),(106,2306),(140,11114)]),([1,2,3,71,106],20,10,[(4,5377),(105,2306)]),([1,2,3,71,140],20,10,[(4,5633),(105,11114)]),([1,2,3,105,140],21,9,[(4,6145),(70,8451),(71,11114),(106,1282)]),([1,2,3,105,157],22,8,[(4,6401),(53,2564),(106,1538)]),([1,2,3,106,107],20,10,[(4,6657),(105,2)]),([1,2,3,106,108],20,10,[(4,6913),(105,258)]),([1,2,3,106,131],20,10,[(4,7169),(53,11265),(105,1026)]),([1,2,3,106,140],20,10,[(4,7425),(105,1282)]),([1,2,3,106,157],20,10,[(53,11521),(105,1538)]),([1,2,3,106,159],20,10,[(6,9729),(53,5959)]),([1,2,3,106,180],20,10,[(6,9985),(53,11777)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,105],20,10,[]),([1,2,4,5,107],20,10,[]),([1,2,4,7,8],21,9,[]),([1,2,4,7,105],20,10,[]),([1,2,4,7,108],20,10,[]),([1,2,4,8,16],24,6,[(3,2817),(6,3689),(12,6557),(32,12289),(71,12545),(75,12801),(105,12290),(106,13057),(142,13313),(150,13569)]),([1,2,4,8,24],20,10,[]),([1,2,4,8,31],21,9,[]),([1,2,4,8,32],20,10,[(16,12289)]),([1,2,4,8,45],20,10,[]),([1,2,4,8,53],21,9,[(3,3073),(105,13058),(106,13825)]),([1,2,4,8,62],20,10,[]),([1,2,4,8,70],20,10,[]),([1,2,4,8,71],24,6,[(3,3329),(6,6249),(16,12545),(75,14081),(105,13314),(140,8810),(142,9525)]),([1,2,4,8,75],22,8,[(16,12801),(71,14081),(105,13570),(142,11395),(150,14337)]),([1,2,4,8,79],20,10,[]),([1,2,4,8,90],20,10,[]),([1,2,4,8,106],22,8,[(3,3841),(6,4713),(16,13057),(53,13825),(105,2818)]),([1,2,4,8,107],20,10,[]),([1,2,4,8,108],20,10,[]),([1,2,4,8,120],20,10,[]),([1,2,4,8,127],21,9,[]),([1,2,4,8,140],22,8,[(71,8810),(105,12546),(142,14593)]),([1,2,4,8,142],24,6,[(3,4097),(6,5225),(16,13313),(71,9525),(75,11395),(105,12802),(140,14593),(150,14849)]),([1,2,4,8,150],21,9,[(16,13569),(75,14337),(142,14849)]),([1,2,4,8,157],20,10,[(105,12292)]),([1,2,4,8,158],20,10,[]),([1,2,4,8,168],20,10,[]),([1,2,4,8,180],20,10,[]),([1,2,4,31,71],20,10,[(142,11829)]),([1,2,4,31,120],20,10,[]),([1,2,4,53,106],22,8,[(3,4865),(6,10857),(8,13825),(105,3842),(131,15105)]),([1,2,4,70,71],21,9,[(105,14594),(140,771),(142,11573)]),([1,2,4,71,75],21,9,[(8,14081),(105,14850),(140,8298),(142,4917)]),([1,2,4,71,106],21,9,[(3,5377),(105,4098),(140,9834),(142,12085)]),([1,2,4,71,120],20,10,[(140,10090)]),([1,2,4,71,127],20,10,[(142,10549)]),([1,2,4,71,168],20,10,[(140,9066)]),([1,2,4,75,142],22,8,[(8,11395),(71,4917),(105,14338),(140,15361),(150,15235)]),([1,2,4,106,140],20,10,[(3,7425),(71,9834),(105,3330)]),([1,2,4,106,142],20,10,[(3,7681),(71,12085)]),([1,2,4,127,168],20,10,[]),([1,2,4,140,142],22,8,[(8,14593),(70,7939),(71,1898),(75,15361),(105,14082)]),([1,2,6,53,106],21,9,[(3,9473),(4,10857),(105,4354)]),([1,2,53,106,157],21,9,[(3,11521),(105,516),(131,15502)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(53,513),(71,769),(105,1025),(106,1281),(142,1537)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1793),(105,2049),(106,2305)]),([1,2,3,4,6,53],31,11,[(8,513),(106,2561)]),([1,2,3,4,6,71],31,11,[(8,769),(106,2817)]),([1,2,3,4,6,105],33,9,[(8,1025),(12,2049),(106,2)]),([1,2,3,4,6,106],36,6,[(8,1281),(12,2305),(53,2561),(71,2817),(105,2),(109,3073)]),([1,2,3,4,6,140],30,12,[]),([1,2,3,4,6,142],30,12,[(8,1537)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],31,11,[(6,257)]),([1,2,3,4,8,53],30,12,[(6,513),(106,3329)]),([1,2,3,4,8,71],31,11,[(6,769),(142,3585)]),([1,2,3,4,8,105],32,10,[(6,1025),(106,258)]),([1,2,3,4,8,106],33,9,[(6,1281),(53,3329),(105,258)]),([1,2,3,4,8,142],31,11,[(6,1537),(71,3585)]),([1,2,3,4,12,106],31,11,[(6,2305)]),([1,2,3,4,53,105],31,11,[(106,1282)]),([1,2,3,4,53,106],34,8,[(6,2561),(8,3329),(105,1282),(131,3841)]),([1,2,3,4,71,105],31,11,[(106,1538),(140,4097)]),([1,2,3,4,71,106],31,11,[(6,2817),(105,1538)]),([1,2,3,4,71,140],31,11,[(105,4097),(142,3178)]),([1,2,3,4,71,142],31,11,[(8,3585),(140,3178)]),([1,2,3,4,105,140],31,11,[(71,4097),(106,770)]),([1,2,3,4,105,157],31,11,[(106,1026)]),([1,2,3,4,106,107],30,12,[]),([1,2,3,4,106,108],30,12,[]),([1,2,3,4,106,131],30,12,[(53,3841),(105,514)]),([1,2,3,4,106,140],30,12,[(105,770)]),([1,2,3,4,106,142],30,12,[]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,106],31,11,[(4,1281),(53,4353)]),([1,2,3,6,9,106],30,12,[]),([1,2,3,6,12,106],33,9,[(4,2305),(53,4609),(105,1794)]),([1,2,3,6,43,106],30,12,[]),([1,2,3,6,53,105],30,12,[(106,2306)]),([1,2,3,6,53,106],35,7,[(4,2561),(8,4353),(12,4609),(105,2306),(109,4236),(131,4865),(159,3655)]),([1,2,3,6,106,159],30,12,[(53,3655)]),([1,2,3,6,106,180],30,12,[]),([1,2,3,8,53,106],30,12,[(4,3329),(6,4353)]),([1,2,3,43,53,106],30,12,[]),([1,2,3,53,105,131],30,12,[(106,2562)]),([1,2,3,53,106,109],30,12,[(6,4236)]),([1,2,3,53,106,131],33,9,[(4,3841),(6,4865),(105,2562)]),([1,2,3,53,106,157],31,11,[(105,4)]),([1,2,3,53,106,180],30,12,[]),([1,2,3,53,106,184],30,12,[]),([1,2,4,8,16,32],31,11,[]),([1,2,4,8,16,71],31,11,[(142,4661)]),([1,2,4,8,16,75],31,11,[(142,4995)]),([1,2,4,8,16,106],30,12,[]),([1,2,4,8,16,142],32,10,[(71,4661),(75,4995)]),([1,2,4,8,16,150],30,12,[]),([1,2,4,8,53,106],30,12,[(3,3329)]),([1,2,4,8,71,75],31,11,[(142,2613)]),([1,2,4,8,75,150],30,12,[(142,3971)]),([1,2,4,8,140,142],31,11,[(71,2410)]),([1,2,4,8,142,150],30,12,[(71,4405),(75,3971)]),([1,2,4,53,106,131],30,12,[(3,3841),(105,3330)]),([1,2,4,75,140,142],30,12,[(71,1386)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger209_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(106,513)]),([1,2,3,4,6,8,16],43,13,[(12,1)]),([1,2,3,4,6,8,53],42,14,[(106,769)]),([1,2,3,4,6,8,71],42,14,[]),([1,2,3,4,6,8,105],43,13,[(106,2)]),([1,2,3,4,6,8,106],46,10,[(12,513),(53,769),(105,2)]),([1,2,3,4,6,8,142],42,14,[]),([1,2,3,4,6,12,24],42,14,[(8,257)]),([1,2,3,4,6,12,105],42,14,[(106,258)]),([1,2,3,4,6,12,106],46,10,[(8,513),(53,1025),(105,258)]),([1,2,3,4,6,53,106],46,10,[(8,769),(12,1025),(105,514)]),([1,2,3,4,6,71,106],42,14,[]),([1,2,3,4,6,106,109],42,14,[]),([1,2,3,4,8,53,106],43,13,[(6,769)]),([1,2,3,4,8,71,142],42,14,[]),([1,2,3,4,53,106,131],43,13,[(105,770)]),([1,2,3,4,71,105,140],42,14,[]),([1,2,3,6,8,53,106],42,14,[(4,769)]),([1,2,3,6,12,53,106],43,13,[(4,1025)]),([1,2,3,6,53,106,131],43,13,[(105,1026)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals209 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,106],2,2),([1,2,3,4,6,8,53,106],0,4),([1,2,3,4,6,12,53,106],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows209 : ℕ → List (List ℕ)
  | 1 => ledger209_1.map Prod.fst
  | 2 => ledger209_2.map Prod.fst
  | 3 => ledger209_3.map Prod.fst
  | 4 => ledger209_4.map Prod.fst
  | 5 => ledger209_5.map Prod.fst
  | 6 => ledger209_6.map Prod.fst
  | 7 => ledger209_7.map Prod.fst
  | 8 => terminals209.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse209_ok : InverseCheck 209 inverse209 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights209_ok : WeightCheck 209 inverse209 weights209 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal209_ok : (terminals209.all (checkSpecialTerminal 209)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers209_ok : ∀ n : Fin 9, ((rows209 n.val).all (checkSpecialMembers 209)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_1_0 : (((ledger209_1.drop 0).take 12).all (fastCheckPlan 209 1 inverse209 weights209 (rows209 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_1_ok : ledger209_1.all (fastCheckPlan 209 1 inverse209 weights209 (rows209 2)) = true := by
  conv_lhs => rw [show ledger209_1 = ((ledger209_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted209_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_2_0 : (((ledger209_2.drop 0).take 12).all (fastCheckPlan 209 2 inverse209 weights209 (rows209 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_2_ok : ledger209_2.all (fastCheckPlan 209 2 inverse209 weights209 (rows209 3)) = true := by
  conv_lhs => rw [show ledger209_2 = ((ledger209_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted209_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_3_0 : (((ledger209_3.drop 0).take 12).all (fastCheckPlan 209 3 inverse209 weights209 (rows209 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_3_1 : (((ledger209_3.drop 12).take 12).all (fastCheckPlan 209 3 inverse209 weights209 (rows209 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_3_2 : (((ledger209_3.drop 24).take 12).all (fastCheckPlan 209 3 inverse209 weights209 (rows209 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_3_ok : ledger209_3.all (fastCheckPlan 209 3 inverse209 weights209 (rows209 4)) = true := by
  conv_lhs => rw [show ledger209_3 = ((ledger209_3.drop 0).take 12) ++ ((ledger209_3.drop 12).take 12) ++ ((ledger209_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted209_3_0,accepted209_3_1,accepted209_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_4_0 : (((ledger209_4.drop 0).take 12).all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_4_1 : (((ledger209_4.drop 12).take 12).all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_4_2 : (((ledger209_4.drop 24).take 12).all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_4_3 : (((ledger209_4.drop 36).take 12).all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_4_4 : (((ledger209_4.drop 48).take 12).all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_4_5 : (((ledger209_4.drop 60).take 12).all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_4_ok : ledger209_4.all (fastCheckPlan 209 4 inverse209 weights209 (rows209 5)) = true := by
  conv_lhs => rw [show ledger209_4 = ((ledger209_4.drop 0).take 12) ++ ((ledger209_4.drop 12).take 12) ++ ((ledger209_4.drop 24).take 12) ++ ((ledger209_4.drop 36).take 12) ++ ((ledger209_4.drop 48).take 12) ++ ((ledger209_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted209_4_0,accepted209_4_1,accepted209_4_2,accepted209_4_3,accepted209_4_4,accepted209_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_0 : (((ledger209_5.drop 0).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_1 : (((ledger209_5.drop 12).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_2 : (((ledger209_5.drop 24).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_3 : (((ledger209_5.drop 36).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_4 : (((ledger209_5.drop 48).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_5 : (((ledger209_5.drop 60).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_5_6 : (((ledger209_5.drop 72).take 12).all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_5_ok : ledger209_5.all (fastCheckPlan 209 5 inverse209 weights209 (rows209 6)) = true := by
  conv_lhs => rw [show ledger209_5 = ((ledger209_5.drop 0).take 12) ++ ((ledger209_5.drop 12).take 12) ++ ((ledger209_5.drop 24).take 12) ++ ((ledger209_5.drop 36).take 12) ++ ((ledger209_5.drop 48).take 12) ++ ((ledger209_5.drop 60).take 12) ++ ((ledger209_5.drop 72).take 12) from rfl]
  simp only [List.all_append,accepted209_5_0,accepted209_5_1,accepted209_5_2,accepted209_5_3,accepted209_5_4,accepted209_5_5,accepted209_5_6,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_6_0 : (((ledger209_6.drop 0).take 12).all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_6_1 : (((ledger209_6.drop 12).take 12).all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_6_2 : (((ledger209_6.drop 24).take 12).all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_6_3 : (((ledger209_6.drop 36).take 12).all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_6_4 : (((ledger209_6.drop 48).take 12).all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_6_5 : (((ledger209_6.drop 60).take 12).all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_6_ok : ledger209_6.all (fastCheckPlan 209 6 inverse209 weights209 (rows209 7)) = true := by
  conv_lhs => rw [show ledger209_6 = ((ledger209_6.drop 0).take 12) ++ ((ledger209_6.drop 12).take 12) ++ ((ledger209_6.drop 24).take 12) ++ ((ledger209_6.drop 36).take 12) ++ ((ledger209_6.drop 48).take 12) ++ ((ledger209_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted209_6_0,accepted209_6_1,accepted209_6_2,accepted209_6_3,accepted209_6_4,accepted209_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_7_0 : (((ledger209_7.drop 0).take 12).all (fastCheckPlan 209 7 inverse209 weights209 (rows209 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted209_7_1 : (((ledger209_7.drop 12).take 12).all (fastCheckPlan 209 7 inverse209 weights209 (rows209 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage209_7_ok : ledger209_7.all (fastCheckPlan 209 7 inverse209 weights209 (rows209 8)) = true := by
  conv_lhs => rw [show ledger209_7 = ((ledger209_7.drop 0).take 12) ++ ((ledger209_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted209_7_0,accepted209_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_1_ok (r : List ℕ) (hr : r ∈ rows209 1) :
    ∃ p t s, fastCheckPlan 209 1 inverse209 weights209 (rows209 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_2_ok (r : List ℕ) (hr : r ∈ rows209 2) :
    ∃ p t s, fastCheckPlan 209 2 inverse209 weights209 (rows209 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_3_ok (r : List ℕ) (hr : r ∈ rows209 3) :
    ∃ p t s, fastCheckPlan 209 3 inverse209 weights209 (rows209 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_4_ok (r : List ℕ) (hr : r ∈ rows209 4) :
    ∃ p t s, fastCheckPlan 209 4 inverse209 weights209 (rows209 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_5_ok (r : List ℕ) (hr : r ∈ rows209 5) :
    ∃ p t s, fastCheckPlan 209 5 inverse209 weights209 (rows209 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_6_ok (r : List ℕ) (hr : r ∈ rows209 6) :
    ∃ p t s, fastCheckPlan 209 6 inverse209 weights209 (rows209 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps209_7_ok (r : List ℕ) (hr : r ∈ rows209 7) :
    ∃ p t s, fastCheckPlan 209 7 inverse209 weights209 (rows209 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage209_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial209 : NumericSpecialCertificate 209 inverse209 weights209 rows209 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers209_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps209_1_ok r hr
    · exact steps209_2_ok r hr
    · exact steps209_3_ok r hr
    · exact steps209_4_ok r hr
    · exact steps209_5_ok r hr
    · exact steps209_6_ok r hr
    · exact steps209_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal209_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special209 (hc : (209:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 209 (coefUnits8 209 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 209) hc inverse209_ok weights209_ok certSpecial209⟩
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse221 : ℕ := 14324084664418212498245018775267343150672165016014764289332295383353006828865008615916786794159309655555112032568260705340978544275221370838521669435638882240343899998585424841377906612232608122473656987682210285092323370444639037598122259544452841946659055903384465371129984226729244483581595174546105948220909458679637237691807663594545581951050570871095385846496056303601747247986570489877717779592015247364763028054190320789747828886355419307987447958606412235585117135290819244135350524959331176907370299223668297304566043443456
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights221 : ℕ := 157962235247475240622330454310915287757160551718962272715678741225812459901518233949000108670871497020028779176569376149142631633591610910136264774644971621831412844286658404031679548855413890682526124160792582245504401007539866954344748809187620929612691793910374716197506000173100517975584106679568714830300613687801049629244258092691621330743748729327591063328570138573521379536431234950192104635684145678859726206140086902048303742858555187578660742554558201593856
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(56,769),(74,259),(75,824),(111,2),(112,1025),(148,1136),(166,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(45,1537),(56,1793),(57,2049),(64,2305),(74,2561),(75,2817),(76,3073),(90,3329),(95,3585),(111,258),(112,3841),(113,4097),(114,4353),(133,4609),(148,4865),(149,5121),(150,5377),(159,5633),(166,5889),(167,6145),(178,6401),(190,6657)]),([1,3],2,4,[(2,1),(4,6913),(6,2634),(56,7169),(111,770),(112,5012)]),([1,4],2,4,[(2,257),(3,6913),(8,6054),(75,7224),(111,1282)]),([1,56],2,4,[(2,1793),(3,7169),(28,5526),(111,3842),(112,2891),(166,6916)]),([1,112],2,4,[(2,3841),(3,5012),(56,2891),(111,2)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(56,769),(75,1025),(111,1281),(112,1537),(148,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1391),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(28,3841),(32,4097),(45,4353),(56,4609),(57,4865),(64,5121),(74,5377),(75,5633),(76,5889),(77,6145),(79,6401),(83,6657),(90,6913),(95,7169),(97,7425),(111,2562),(112,7681),(113,7937),(114,8193),(128,8449),(133,8705),(135,8961),(139,9217),(148,9473),(149,9729),(150,9985),(152,10241),(158,10497),(159,10753),(166,11009),(167,11265),(178,11521),(180,11777),(190,12033),(194,12289)]),([1,2,5],6,6,[(4,2049),(111,2818),(113,12545)]),([1,2,6],7,5,[(3,257),(4,1391),(8,12801),(12,13057),(111,3074),(112,13313)]),([1,2,7],6,6,[(4,2305),(111,3330),(114,13569)]),([1,2,8],7,5,[(3,513),(4,2561),(6,12801),(16,13825),(75,14081),(111,3586),(150,14337)]),([1,2,45],6,6,[(4,4353),(90,14849),(111,6914),(133,12657)]),([1,2,56],7,5,[(3,769),(4,4609),(28,14593),(111,7682),(112,15105),(166,15361)]),([1,2,57],6,6,[(4,4865),(111,8194),(114,15617)]),([1,2,64],6,6,[(4,5121),(111,8450)]),([1,2,74],7,5,[(4,5377),(37,13062),(75,15873),(111,9474),(148,259),(166,16129)]),([1,2,75],8,4,[(3,1025),(4,5633),(8,14081),(74,15873),(111,9986),(112,16385),(148,1648),(150,15160)]),([1,2,76],6,6,[(4,5889),(111,10242)]),([1,2,90],6,6,[(4,6913),(45,14849),(111,11778)]),([1,2,95],6,6,[(4,7169),(111,12034),(190,13682)]),([1,2,112],8,4,[(3,1537),(4,7681),(6,13313),(56,15105),(75,16385),(111,2),(148,16641),(166,16897)]),([1,2,113],6,6,[(4,7937),(5,12545),(111,2050),(167,14893)]),([1,2,114],6,6,[(4,8193),(7,13569),(57,15617),(111,2306)]),([1,2,133],6,6,[(4,8705),(45,12657),(111,4354)]),([1,2,148],8,4,[(3,1793),(4,9473),(74,259),(75,1648),(111,5634),(112,16641),(150,17153),(166,17409)]),([1,2,149],6,6,[(4,9729),(111,6146)]),([1,2,150],7,5,[(4,9985),(8,14337),(75,15160),(79,14620),(111,6402),(148,17153)]),([1,2,159],6,6,[(4,10753),(111,7426),(190,15673)]),([1,2,166],7,5,[(4,11009),(56,15361),(74,16129),(83,13832),(111,2564),(112,16897),(148,17409)]),([1,2,167],6,6,[(4,11265),(111,7938),(113,14893)]),([1,2,178],6,6,[(4,11521),(111,8962)]),([1,2,190],6,6,[(4,12033),(95,13682),(111,10754),(159,15673)]),([1,3,4],6,6,[(2,1),(6,15946),(8,15526),(111,12802),(112,17300)]),([1,3,56],6,6,[(2,769),(6,16202),(28,14486),(111,13314),(112,5707)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(56,1281),(75,1537),(111,1793),(112,2049),(113,2305),(114,2561),(148,2817),(150,3073)]),([1,2,3,6],15,5,[(4,257),(8,3329),(12,3585),(56,3841),(111,4097),(112,4353)]),([1,2,3,8],12,8,[(4,769),(6,3329),(112,4609)]),([1,2,3,56],13,7,[(4,1281),(6,3841),(111,5377),(112,5633)]),([1,2,3,75],12,8,[(4,1537),(111,6401),(112,6657),(148,6913)]),([1,2,3,111],15,5,[(4,1793),(6,4097),(56,5377),(74,6145),(75,6401),(112,258),(148,7169),(166,7425)]),([1,2,3,112],16,4,[(4,2049),(6,4353),(8,4609),(12,4865),(28,5121),(56,5633),(64,5889),(75,6657),(111,258),(113,7681),(114,7937),(115,7060),(148,8193),(166,8449),(168,8705),(178,8961)]),([1,2,3,148],12,8,[(4,2817),(75,6913),(111,7169),(112,8193)]),([1,2,4,5],13,7,[(3,1),(8,9217),(111,9473),(113,9729)]),([1,2,4,7],13,7,[(3,513),(8,9985),(111,10241),(114,10497)]),([1,2,4,8],17,3,[(3,769),(5,9217),(6,1903),(7,9985),(10,9583),(12,7590),(14,10351),(16,10753),(24,11009),(28,11265),(32,11521),(45,11777),(56,12033),(57,12289),(64,12545),(74,12801),(75,13057),(79,13313),(83,13569),(90,13825),(95,14081),(97,14337),(111,10754),(112,14593),(113,14849),(114,15105),(139,15361),(148,15617),(150,15873),(158,16129),(159,16385),(166,16641),(167,16897),(180,17153),(190,17409),(194,17665)]),([1,2,4,10],12,8,[(8,9583)]),([1,2,4,12],13,7,[(3,1025),(6,4207),(8,7590),(111,11010)]),([1,2,4,14],12,8,[(8,10351),(111,11266)]),([1,2,4,16],13,7,[(8,10753),(111,11522)]),([1,2,4,28],12,8,[(8,11265),(111,12034)]),([1,2,4,32],12,8,[(8,11521),(111,12546)]),([1,2,4,45],13,7,[(8,11777),(75,17921),(90,18177),(111,13826)]),([1,2,4,56],13,7,[(3,1281),(8,12033),(111,14594),(112,18433)]),([1,2,4,57],12,8,[(8,12289),(111,15106)]),([1,2,4,64],12,8,[(8,12545)]),([1,2,4,74],13,7,[(8,12801),(75,18689),(111,15618),(148,3587)]),([1,2,4,75],16,4,[(3,1537),(6,7279),(8,13057),(45,17921),(74,18689),(79,18945),(90,19201),(111,15874),(112,19457),(148,4464),(150,5688),(159,19713),(190,19969)]),([1,2,4,76],12,8,[]),([1,2,4,77],12,8,[]),([1,2,4,79],13,7,[(8,13313),(75,18945),(111,16130),(150,20225)]),([1,2,4,83],12,8,[(8,13569),(111,16642)]),([1,2,4,90],13,7,[(8,13825),(45,18177),(75,19201),(111,17154)]),([1,2,4,95],12,8,[(8,14081),(111,17410)]),([1,2,4,97],12,8,[(8,14337),(111,17666)]),([1,2,4,112],15,5,[(3,2049),(6,5487),(8,14593),(56,18433),(75,19457),(111,770),(148,20481),(150,20737)]),([1,2,4,113],13,7,[(3,2305),(5,9729),(8,14849),(111,9218)]),([1,2,4,114],13,7,[(3,2561),(7,10497),(8,15105),(111,9986)]),([1,2,4,128],12,8,[]),([1,2,4,133],12,8,[(111,11778)]),([1,2,4,135],12,8,[]),([1,2,4,139],12,8,[(8,15361),(111,12290)]),([1,2,4,148],15,5,[(3,2817),(6,6255),(8,15617),(74,3587),(75,4464),(111,13058),(112,20481),(150,20993)]),([1,2,4,149],12,8,[]),([1,2,4,150],15,5,[(3,3073),(6,6511),(8,15873),(75,5688),(79,20225),(111,13314),(112,20737),(148,20993)]),([1,2,4,152],12,8,[(111,13570)]),([1,2,4,158],12,8,[(8,16129),(111,14082)]),([1,2,4,159],13,7,[(8,16385),(75,19713),(111,14338),(190,21249)]),([1,2,4,166],13,7,[(8,16641),(111,10756)]),([1,2,4,167],12,8,[(8,16897),(111,14850)]),([1,2,4,178],12,8,[]),([1,2,4,180],12,8,[(8,17153),(111,15362)]),([1,2,4,190],13,7,[(8,17409),(75,19969),(111,16386),(159,21249)]),([1,2,4,194],12,8,[(8,17665),(111,16898)]),([1,2,5,113],12,8,[(4,9729),(167,18221)]),([1,2,6,8],12,8,[(3,3329),(4,1903)]),([1,2,6,12],12,8,[(3,3585),(4,4207)]),([1,2,6,112],13,7,[(3,4353),(4,5487),(56,21505),(111,1026)]),([1,2,7,114],12,8,[(4,10497),(57,21438)]),([1,2,8,16],12,8,[(4,10753)]),([1,2,8,75],12,8,[(4,13057),(148,4976),(150,21560)]),([1,2,8,150],12,8,[(4,15873),(75,21560)]),([1,2,28,56],12,8,[(111,18434),(112,20374)]),([1,2,45,90],12,8,[(4,18177),(133,9841)]),([1,2,56,112],15,5,[(3,5633),(4,18433),(6,21505),(28,20374),(111,2050),(166,21761)]),([1,2,56,166],12,8,[(111,772),(112,21761)]),([1,2,57,114],12,8,[(7,21438),(111,10498)]),([1,2,74,75],13,7,[(4,18689),(111,20994),(148,259),(150,21816)]),([1,2,74,166],12,8,[(111,13060),(148,3843)]),([1,2,75,112],12,8,[(3,6657),(4,19457),(111,3074),(148,8816)]),([1,2,112,148],12,8,[(3,8193),(4,20481),(75,8816),(111,1538)]),([1,2,112,166],12,8,[(3,8449),(56,21761),(111,1794)]),([1,2,148,150],13,7,[(4,20993),(74,3331),(75,2160),(111,18946)]),([1,2,148,166],12,8,[(74,3843),(75,5232),(111,15876)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(56,1025),(75,1281),(111,1537),(112,1793),(148,2049),(150,2305)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,2561),(16,2817),(56,3073),(75,3329),(111,3585),(112,3841),(150,4097)]),([1,2,3,4,12],21,9,[(6,769),(8,2561),(112,4353)]),([1,2,3,4,56],21,9,[(6,1025),(8,3073),(111,4865),(112,5121)]),([1,2,3,4,75],22,8,[(6,1281),(8,3329),(111,5377),(112,5633),(148,5889),(150,6145)]),([1,2,3,4,111],24,6,[(6,1537),(8,3585),(56,4865),(75,5377),(112,514),(148,6401),(166,6657)]),([1,2,3,4,112],25,5,[(6,1793),(8,3841),(12,4353),(28,4609),(56,5121),(75,5633),(111,514),(113,6913),(114,7169),(148,7425),(150,7681)]),([1,2,3,4,113],20,10,[(112,6913)]),([1,2,3,4,114],20,10,[(112,7169)]),([1,2,3,4,148],21,9,[(6,2049),(75,5889),(111,6401),(112,7425)]),([1,2,3,4,150],21,9,[(6,2305),(8,4097),(75,6145),(112,7681)]),([1,2,3,6,8],21,9,[(4,513),(12,7937),(112,8193)]),([1,2,3,6,12],22,8,[(4,769),(8,7937),(112,8705)]),([1,2,3,6,56],21,9,[(4,1025),(111,8961),(112,9217)]),([1,2,3,6,111],22,8,[(4,1537),(56,8961),(112,770)]),([1,2,3,6,112],25,5,[(4,1793),(8,8193),(9,8449),(12,8705),(56,9217),(64,9473),(111,770),(115,6036),(168,9729),(178,9985)]),([1,2,3,8,112],20,10,[(4,3841),(6,8193),(56,10241)]),([1,2,3,12,112],20,10,[(4,4353),(6,8705)]),([1,2,3,28,112],20,10,[(4,4609),(56,10753),(111,1026)]),([1,2,3,56,111],22,8,[(4,4865),(6,8961),(28,10497),(112,1794),(166,2564)]),([1,2,3,56,112],25,5,[(4,5121),(6,9217),(8,10241),(28,10753),(64,11009),(84,11265),(111,1794),(115,11521),(166,11777),(168,6219),(178,12033)]),([1,2,3,64,112],20,10,[(6,9473),(56,11009)]),([1,2,3,74,111],20,10,[(112,2050),(148,8451)]),([1,2,3,75,111],20,10,[(4,5377),(112,2306),(148,11632)]),([1,2,3,75,112],20,10,[(4,5633),(111,2306)]),([1,2,3,75,148],20,10,[(4,5889),(111,11632)]),([1,2,3,111,148],21,9,[(4,6401),(74,8451),(75,11632),(112,1282)]),([1,2,3,111,166],22,8,[(4,6657),(56,2564),(112,1538)]),([1,2,3,112,113],20,10,[(4,6913),(111,2)]),([1,2,3,112,114],20,10,[(4,7169),(111,258)]),([1,2,3,112,148],20,10,[(4,7425),(111,1282)]),([1,2,3,112,166],20,10,[(56,11777),(111,1538)]),([1,2,3,112,168],20,10,[(6,9729),(56,6219)]),([1,2,3,112,178],20,10,[(6,9985),(56,12033)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,111],20,10,[]),([1,2,4,5,113],20,10,[]),([1,2,4,7,8],21,9,[]),([1,2,4,7,111],20,10,[]),([1,2,4,7,114],20,10,[]),([1,2,4,8,16],24,6,[(3,2817),(6,3695),(12,6822),(32,12289),(75,12545),(79,12801),(111,12290),(112,13057),(150,13313),(158,13569)]),([1,2,4,8,24],20,10,[]),([1,2,4,8,28],20,10,[]),([1,2,4,8,32],21,9,[(16,12289)]),([1,2,4,8,45],20,10,[]),([1,2,4,8,56],21,9,[(3,3073),(111,13058),(112,13825)]),([1,2,4,8,57],20,10,[]),([1,2,4,8,64],20,10,[]),([1,2,4,8,74],20,10,[]),([1,2,4,8,75],24,6,[(3,3329),(6,6511),(16,12545),(79,14081),(111,13314),(148,8816),(150,9272)]),([1,2,4,8,79],22,8,[(16,12801),(75,14081),(111,13570),(150,10780),(158,14337)]),([1,2,4,8,83],20,10,[]),([1,2,4,8,90],21,9,[]),([1,2,4,8,95],20,10,[]),([1,2,4,8,97],20,10,[]),([1,2,4,8,112],22,8,[(3,3841),(6,4975),(16,13057),(56,13825),(111,2818)]),([1,2,4,8,113],20,10,[]),([1,2,4,8,114],20,10,[]),([1,2,4,8,139],20,10,[]),([1,2,4,8,148],22,8,[(75,8816),(111,12546),(150,14593)]),([1,2,4,8,150],24,6,[(3,4097),(6,5487),(16,13313),(75,9272),(79,10780),(111,12802),(148,14593),(158,14849)]),([1,2,4,8,158],21,9,[(16,13569),(79,14337),(150,14849)]),([1,2,4,8,159],21,9,[]),([1,2,4,8,166],21,9,[(111,12292)]),([1,2,4,8,167],20,10,[]),([1,2,4,8,180],20,10,[]),([1,2,4,8,190],20,10,[]),([1,2,4,8,194],20,10,[]),([1,2,4,45,75],20,10,[(148,10096)]),([1,2,4,45,90],20,10,[]),([1,2,4,56,112],22,8,[(3,5121),(6,10607),(8,13825),(28,15105),(111,3842)]),([1,2,4,74,75],21,9,[(111,14594),(148,771),(150,11832)]),([1,2,4,75,79],21,9,[(8,14081),(111,14850),(148,8304),(150,5176)]),([1,2,4,75,90],20,10,[(150,12088)]),([1,2,4,75,112],21,9,[(3,5633),(111,4098),(148,9840),(150,11320)]),([1,2,4,75,159],20,10,[(150,11064)]),([1,2,4,75,190],20,10,[(148,9584)]),([1,2,4,79,150],22,8,[(8,10780),(75,5176),(111,14338),(148,15361),(158,15132)]),([1,2,4,112,148],20,10,[(3,7425),(75,9840),(111,3330)]),([1,2,4,112,150],20,10,[(3,7681),(75,11320)]),([1,2,4,148,150],22,8,[(8,14593),(74,7939),(75,1904),(79,15361),(111,14082)]),([1,2,4,159,190],20,10,[]),([1,2,6,56,112],21,9,[(3,9217),(4,10607),(111,4354)]),([1,2,56,112,166],21,9,[(3,11777),(28,15510),(111,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(56,513),(75,769),(111,1025),(112,1281),(150,1537)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1793),(111,2049),(112,2305)]),([1,2,3,4,6,56],31,11,[(8,513),(112,2561)]),([1,2,3,4,6,75],31,11,[(8,769),(112,2817)]),([1,2,3,4,6,111],33,9,[(8,1025),(12,2049),(112,2)]),([1,2,3,4,6,112],36,6,[(8,1281),(12,2305),(56,2561),(75,2817),(111,2),(115,3073)]),([1,2,3,4,6,148],30,12,[]),([1,2,3,4,6,150],30,12,[(8,1537)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],31,11,[(6,257)]),([1,2,3,4,8,56],30,12,[(6,513),(112,3329)]),([1,2,3,4,8,75],31,11,[(6,769),(150,3585)]),([1,2,3,4,8,111],32,10,[(6,1025),(112,258)]),([1,2,3,4,8,112],33,9,[(6,1281),(56,3329),(111,258)]),([1,2,3,4,8,150],31,11,[(6,1537),(75,3585)]),([1,2,3,4,12,112],31,11,[(6,2305)]),([1,2,3,4,28,112],30,12,[(56,3841),(111,514)]),([1,2,3,4,56,111],31,11,[(112,1282)]),([1,2,3,4,56,112],34,8,[(6,2561),(8,3329),(28,3841),(111,1282)]),([1,2,3,4,75,111],31,11,[(112,1538),(148,4097)]),([1,2,3,4,75,112],31,11,[(6,2817),(111,1538)]),([1,2,3,4,75,148],31,11,[(111,4097),(150,3184)]),([1,2,3,4,75,150],31,11,[(8,3585),(148,3184)]),([1,2,3,4,111,148],31,11,[(75,4097),(112,770)]),([1,2,3,4,111,166],31,11,[(112,1026)]),([1,2,3,4,112,113],30,12,[]),([1,2,3,4,112,114],30,12,[]),([1,2,3,4,112,148],30,12,[(111,770)]),([1,2,3,4,112,150],30,12,[]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,112],31,11,[(4,1281),(56,4353)]),([1,2,3,6,9,112],30,12,[]),([1,2,3,6,12,112],33,9,[(4,2305),(56,4609),(111,1794)]),([1,2,3,6,56,111],30,12,[(112,2306)]),([1,2,3,6,56,112],35,7,[(4,2561),(8,4353),(12,4609),(28,4865),(111,2306),(115,4244),(168,3659)]),([1,2,3,6,64,112],30,12,[]),([1,2,3,6,112,168],30,12,[(56,3659)]),([1,2,3,6,112,178],30,12,[]),([1,2,3,8,56,112],30,12,[(4,3329),(6,4353)]),([1,2,3,28,56,111],30,12,[(112,2562)]),([1,2,3,28,56,112],33,9,[(4,3841),(6,4865),(111,2562)]),([1,2,3,56,64,112],30,12,[]),([1,2,3,56,84,112],30,12,[]),([1,2,3,56,112,115],30,12,[(6,4244)]),([1,2,3,56,112,166],31,11,[(111,4)]),([1,2,3,56,112,178],30,12,[]),([1,2,4,8,16,32],32,10,[]),([1,2,4,8,16,75],31,11,[(150,4664)]),([1,2,4,8,16,79],31,11,[(150,4892)]),([1,2,4,8,16,112],30,12,[]),([1,2,4,8,16,150],32,10,[(75,4664),(79,4892)]),([1,2,4,8,16,158],30,12,[]),([1,2,4,8,56,112],30,12,[(3,3329)]),([1,2,4,8,75,79],31,11,[(150,2616)]),([1,2,4,8,79,158],30,12,[(150,3868)]),([1,2,4,8,148,150],31,11,[(75,2416)]),([1,2,4,8,150,158],30,12,[(75,4408),(79,3868)]),([1,2,4,28,56,112],30,12,[(3,3841),(111,3330)]),([1,2,4,79,148,150],30,12,[(75,1392)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger221_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(112,513)]),([1,2,3,4,6,8,16],43,13,[(12,1)]),([1,2,3,4,6,8,56],42,14,[(112,769)]),([1,2,3,4,6,8,75],42,14,[]),([1,2,3,4,6,8,111],43,13,[(112,2)]),([1,2,3,4,6,8,112],46,10,[(12,513),(56,769),(111,2)]),([1,2,3,4,6,8,150],42,14,[]),([1,2,3,4,6,12,24],42,14,[(8,257)]),([1,2,3,4,6,12,111],42,14,[(112,258)]),([1,2,3,4,6,12,112],46,10,[(8,513),(56,1025),(111,258)]),([1,2,3,4,6,56,112],46,10,[(8,769),(12,1025),(111,514)]),([1,2,3,4,6,75,112],42,14,[]),([1,2,3,4,6,112,115],42,14,[]),([1,2,3,4,8,56,112],43,13,[(6,769)]),([1,2,3,4,8,75,150],42,14,[]),([1,2,3,4,28,56,112],43,13,[(111,770)]),([1,2,3,4,75,111,148],42,14,[]),([1,2,3,6,8,56,112],42,14,[(4,769)]),([1,2,3,6,12,56,112],43,13,[(4,1025)]),([1,2,3,6,28,56,112],43,13,[(111,1026)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals221 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,112],2,2),([1,2,3,4,6,8,56,112],0,4),([1,2,3,4,6,12,56,112],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows221 : ℕ → List (List ℕ)
  | 1 => ledger221_1.map Prod.fst
  | 2 => ledger221_2.map Prod.fst
  | 3 => ledger221_3.map Prod.fst
  | 4 => ledger221_4.map Prod.fst
  | 5 => ledger221_5.map Prod.fst
  | 6 => ledger221_6.map Prod.fst
  | 7 => ledger221_7.map Prod.fst
  | 8 => terminals221.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse221_ok : InverseCheck 221 inverse221 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights221_ok : WeightCheck 221 inverse221 weights221 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal221_ok : (terminals221.all (checkSpecialTerminal 221)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers221_ok : ∀ n : Fin 9, ((rows221 n.val).all (checkSpecialMembers 221)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_1_0 : (((ledger221_1.drop 0).take 12).all (fastCheckPlan 221 1 inverse221 weights221 (rows221 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_1_ok : ledger221_1.all (fastCheckPlan 221 1 inverse221 weights221 (rows221 2)) = true := by
  conv_lhs => rw [show ledger221_1 = ((ledger221_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted221_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_2_0 : (((ledger221_2.drop 0).take 12).all (fastCheckPlan 221 2 inverse221 weights221 (rows221 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_2_ok : ledger221_2.all (fastCheckPlan 221 2 inverse221 weights221 (rows221 3)) = true := by
  conv_lhs => rw [show ledger221_2 = ((ledger221_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted221_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_3_0 : (((ledger221_3.drop 0).take 12).all (fastCheckPlan 221 3 inverse221 weights221 (rows221 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_3_1 : (((ledger221_3.drop 12).take 12).all (fastCheckPlan 221 3 inverse221 weights221 (rows221 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_3_2 : (((ledger221_3.drop 24).take 12).all (fastCheckPlan 221 3 inverse221 weights221 (rows221 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_3_ok : ledger221_3.all (fastCheckPlan 221 3 inverse221 weights221 (rows221 4)) = true := by
  conv_lhs => rw [show ledger221_3 = ((ledger221_3.drop 0).take 12) ++ ((ledger221_3.drop 12).take 12) ++ ((ledger221_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted221_3_0,accepted221_3_1,accepted221_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_4_0 : (((ledger221_4.drop 0).take 12).all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_4_1 : (((ledger221_4.drop 12).take 12).all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_4_2 : (((ledger221_4.drop 24).take 12).all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_4_3 : (((ledger221_4.drop 36).take 12).all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_4_4 : (((ledger221_4.drop 48).take 12).all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_4_5 : (((ledger221_4.drop 60).take 12).all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_4_ok : ledger221_4.all (fastCheckPlan 221 4 inverse221 weights221 (rows221 5)) = true := by
  conv_lhs => rw [show ledger221_4 = ((ledger221_4.drop 0).take 12) ++ ((ledger221_4.drop 12).take 12) ++ ((ledger221_4.drop 24).take 12) ++ ((ledger221_4.drop 36).take 12) ++ ((ledger221_4.drop 48).take 12) ++ ((ledger221_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted221_4_0,accepted221_4_1,accepted221_4_2,accepted221_4_3,accepted221_4_4,accepted221_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_0 : (((ledger221_5.drop 0).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_1 : (((ledger221_5.drop 12).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_2 : (((ledger221_5.drop 24).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_3 : (((ledger221_5.drop 36).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_4 : (((ledger221_5.drop 48).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_5 : (((ledger221_5.drop 60).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_6 : (((ledger221_5.drop 72).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_5_7 : (((ledger221_5.drop 84).take 12).all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_5_ok : ledger221_5.all (fastCheckPlan 221 5 inverse221 weights221 (rows221 6)) = true := by
  conv_lhs => rw [show ledger221_5 = ((ledger221_5.drop 0).take 12) ++ ((ledger221_5.drop 12).take 12) ++ ((ledger221_5.drop 24).take 12) ++ ((ledger221_5.drop 36).take 12) ++ ((ledger221_5.drop 48).take 12) ++ ((ledger221_5.drop 60).take 12) ++ ((ledger221_5.drop 72).take 12) ++ ((ledger221_5.drop 84).take 12) from rfl]
  simp only [List.all_append,accepted221_5_0,accepted221_5_1,accepted221_5_2,accepted221_5_3,accepted221_5_4,accepted221_5_5,accepted221_5_6,accepted221_5_7,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_6_0 : (((ledger221_6.drop 0).take 12).all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_6_1 : (((ledger221_6.drop 12).take 12).all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_6_2 : (((ledger221_6.drop 24).take 12).all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_6_3 : (((ledger221_6.drop 36).take 12).all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_6_4 : (((ledger221_6.drop 48).take 12).all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_6_5 : (((ledger221_6.drop 60).take 12).all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_6_ok : ledger221_6.all (fastCheckPlan 221 6 inverse221 weights221 (rows221 7)) = true := by
  conv_lhs => rw [show ledger221_6 = ((ledger221_6.drop 0).take 12) ++ ((ledger221_6.drop 12).take 12) ++ ((ledger221_6.drop 24).take 12) ++ ((ledger221_6.drop 36).take 12) ++ ((ledger221_6.drop 48).take 12) ++ ((ledger221_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted221_6_0,accepted221_6_1,accepted221_6_2,accepted221_6_3,accepted221_6_4,accepted221_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_7_0 : (((ledger221_7.drop 0).take 12).all (fastCheckPlan 221 7 inverse221 weights221 (rows221 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted221_7_1 : (((ledger221_7.drop 12).take 12).all (fastCheckPlan 221 7 inverse221 weights221 (rows221 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage221_7_ok : ledger221_7.all (fastCheckPlan 221 7 inverse221 weights221 (rows221 8)) = true := by
  conv_lhs => rw [show ledger221_7 = ((ledger221_7.drop 0).take 12) ++ ((ledger221_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted221_7_0,accepted221_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_1_ok (r : List ℕ) (hr : r ∈ rows221 1) :
    ∃ p t s, fastCheckPlan 221 1 inverse221 weights221 (rows221 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_2_ok (r : List ℕ) (hr : r ∈ rows221 2) :
    ∃ p t s, fastCheckPlan 221 2 inverse221 weights221 (rows221 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_3_ok (r : List ℕ) (hr : r ∈ rows221 3) :
    ∃ p t s, fastCheckPlan 221 3 inverse221 weights221 (rows221 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_4_ok (r : List ℕ) (hr : r ∈ rows221 4) :
    ∃ p t s, fastCheckPlan 221 4 inverse221 weights221 (rows221 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_5_ok (r : List ℕ) (hr : r ∈ rows221 5) :
    ∃ p t s, fastCheckPlan 221 5 inverse221 weights221 (rows221 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_6_ok (r : List ℕ) (hr : r ∈ rows221 6) :
    ∃ p t s, fastCheckPlan 221 6 inverse221 weights221 (rows221 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps221_7_ok (r : List ℕ) (hr : r ∈ rows221 7) :
    ∃ p t s, fastCheckPlan 221 7 inverse221 weights221 (rows221 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage221_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial221 : NumericSpecialCertificate 221 inverse221 weights221 rows221 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers221_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps221_1_ok r hr
    · exact steps221_2_ok r hr
    · exact steps221_3_ok r hr
    · exact steps221_4_ok r hr
    · exact steps221_5_ok r hr
    · exact steps221_6_ok r hr
    · exact steps221_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal221_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special221 (hc : (221:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 221 (coefUnits8 221 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 221) hc inverse221_ok weights221_ok certSpecial221⟩
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse247 : ℕ := 6588949850346889673790588300482259029521675228651644044028450013339285230916893257619098783985507778301378210796436946288897569707911366187053304260625081349248826934404873840386467683549008807872954689925032776430541290218325405433054911243528833370012909062614409867293628151966972051315267727275277350692926054205288170677162341728601170219445113379868888843825244294228055670659288933275007292662803505976657051638251748587977650297922212666136445807631803272592919599700167110727847916594215470310475954012644945781181055263068814145370755337516948190145405416928491904768946317186085683456
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights247 : ℕ := 3873222737373147205502110243457017407073090475794344389532766204204759335748005971272453722267516628955221187806828779988324150117742540137870076348359866582688481363856331481477278694000085725415036432867476260568548750462994481378535071690937774909643571866099381370654636636380510029722919968650242748169899633928016836546507614567375725139121819368987515206171076381766273282807013368080950067377341808686905736078070133405307142048610649441762045075430933436515658369545012741828078791410909794884043646911231885049856
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(62,516),(83,769),(124,2),(125,851),(165,259),(166,1025),(186,1190)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(51,1537),(62,1793),(63,2049),(83,2305),(84,2561),(85,2817),(100,3073),(107,3329),(124,258),(125,3585),(126,3841),(127,4097),(142,4353),(149,4609),(165,4865),(166,5121),(167,5377),(177,5633),(186,5889),(187,6145),(198,6401),(212,6657)]),([1,3],2,4,[(2,1),(4,6913),(6,5029),(124,770),(125,2387),(186,7169)]),([1,4],2,4,[(2,257),(3,6913),(8,1854),(124,1282),(166,7354)]),([1,83],2,4,[(2,2305),(124,5122),(165,3),(166,3709)]),([1,166],2,4,[(2,5121),(4,7354),(83,3709),(85,6074),(124,2818),(165,6915)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(83,769),(124,1025),(125,1281),(166,1537),(186,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1148),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(37,3841),(51,4097),(62,4353),(63,4609),(83,4865),(84,5121),(85,5377),(87,5633),(93,5889),(100,6145),(102,6401),(107,6657),(124,2562),(125,6913),(126,7169),(127,7425),(142,7681),(149,7937),(165,8193),(166,8449),(167,8705),(168,8961),(170,9217),(177,9473),(186,9729),(187,9985),(198,10241),(200,10497),(212,10753),(214,11009)]),([1,2,5],6,6,[(4,2049),(124,2818),(126,11265)]),([1,2,6],7,5,[(3,257),(4,1148),(8,11521),(12,11777),(124,3074),(125,12033)]),([1,2,7],6,6,[(4,2305),(124,3330),(127,12289)]),([1,2,8],7,5,[(3,513),(4,2561),(6,11521),(16,12545),(85,12801),(124,3586),(166,13057)]),([1,2,51],6,6,[(4,4097),(124,6402),(149,13313)]),([1,2,62],7,5,[(4,4353),(31,12552),(83,13569),(124,2564),(125,13825),(165,14081),(186,14337)]),([1,2,63],6,6,[(4,4609),(124,7170),(126,13461)]),([1,2,83],8,4,[(3,769),(4,4865),(62,13569),(85,14593),(124,8450),(125,14849),(165,259),(166,1405)]),([1,2,84],6,6,[(4,5121),(124,8962)]),([1,2,85],7,5,[(4,5377),(8,12801),(83,14593),(124,9218),(166,15105),(170,15361)]),([1,2,100],6,6,[(4,6145),(124,10498)]),([1,2,107],6,6,[(4,6657),(124,11010),(177,15617)]),([1,2,125],8,4,[(3,1281),(4,6913),(6,12033),(62,13825),(83,14849),(124,2),(166,15873),(186,15270)]),([1,2,126],6,6,[(4,7169),(5,11265),(63,13461),(124,2050)]),([1,2,127],6,6,[(4,7425),(7,12289),(124,2306),(187,15793)]),([1,2,142],6,6,[(4,7681),(124,3842)]),([1,2,149],6,6,[(4,7937),(51,13313),(124,4098),(198,11390)]),([1,2,165],7,5,[(4,8193),(62,14081),(83,259),(124,4866),(166,16129),(206,11782)]),([1,2,166],8,4,[(3,1537),(4,8449),(8,13057),(83,1405),(85,15105),(124,5378),(125,15873),(165,16129)]),([1,2,167],6,6,[(4,8705),(124,5634)]),([1,2,177],6,6,[(4,9473),(107,15617),(124,6658),(212,12415)]),([1,2,186],7,5,[(3,1793),(4,9729),(62,14337),(93,15445),(124,6914),(125,15270)]),([1,2,187],6,6,[(4,9985),(124,7426),(127,15793)]),([1,2,198],6,6,[(4,10241),(124,7938),(149,11390)]),([1,2,212],6,6,[(4,10753),(124,9474),(177,12415)]),([1,3,4],6,6,[(2,1),(6,16293),(8,14398),(124,11522),(125,14675)]),([1,3,186],6,6,[(2,1793),(6,14245),(93,12885),(124,12034),(125,8614)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(83,1281),(85,1537),(124,1793),(125,2049),(126,2305),(127,2561),(166,2817),(186,3073)]),([1,2,3,6],15,5,[(4,257),(8,3329),(12,3585),(124,3841),(125,4097),(186,4353)]),([1,2,3,8],12,8,[(4,769),(6,3329),(125,4609)]),([1,2,3,83],12,8,[(4,1281),(124,5889),(125,6145),(166,6401)]),([1,2,3,124],15,5,[(4,1793),(6,3841),(62,5121),(83,5889),(125,258),(165,7169),(166,7425),(186,7681)]),([1,2,3,125],16,4,[(4,2049),(6,4097),(8,4609),(12,4865),(62,5377),(64,5633),(83,6145),(93,6657),(100,6913),(124,258),(126,7937),(127,8193),(128,6483),(142,8449),(166,8705),(186,8961)]),([1,2,3,166],12,8,[(4,2817),(83,6401),(124,7425),(125,8705)]),([1,2,3,186],13,7,[(4,3073),(6,4353),(124,7681),(125,8961)]),([1,2,4,5],13,7,[(3,1),(8,9217),(124,9473),(126,9729)]),([1,2,4,7],13,7,[(3,513),(8,9985),(124,10241),(127,10497)]),([1,2,4,8],17,3,[(3,769),(5,9217),(6,1916),(7,9985),(10,9596),(12,5182),(14,10364),(16,10753),(24,11009),(32,11265),(51,11521),(62,11777),(83,12033),(85,12289),(93,12545),(102,12801),(107,13057),(124,10754),(125,13313),(126,13569),(127,13825),(149,14081),(165,14337),(166,14593),(170,14849),(177,15105),(186,15361),(214,15617)]),([1,2,4,10],12,8,[(8,9596)]),([1,2,4,12],13,7,[(3,1025),(6,3964),(8,5182),(124,11010)]),([1,2,4,14],12,8,[(8,10364)]),([1,2,4,16],13,7,[(8,10753),(124,11266)]),([1,2,4,37],12,8,[]),([1,2,4,51],13,7,[(8,11521),(124,12802),(149,15873),(166,16129)]),([1,2,4,62],13,7,[(8,11777),(124,10756)]),([1,2,4,63],12,8,[(124,13570)]),([1,2,4,83],15,5,[(3,1281),(6,7292),(8,12033),(85,16385),(124,14594),(125,16641),(165,3587),(166,4221)]),([1,2,4,84],12,8,[]),([1,2,4,85],15,5,[(3,1537),(6,7548),(8,12289),(83,16385),(124,14850),(125,16897),(166,9146),(170,17153)]),([1,2,4,87],12,8,[]),([1,2,4,93],12,8,[(8,12545),(124,15362)]),([1,2,4,100],12,8,[]),([1,2,4,102],12,8,[(8,12801)]),([1,2,4,107],13,7,[(8,13057),(124,15618),(166,17409),(177,17665)]),([1,2,4,125],15,5,[(3,2049),(6,7804),(8,13313),(83,16641),(85,16897),(124,770),(166,17921),(186,18177)]),([1,2,4,126],13,7,[(3,2305),(5,9729),(8,13569),(124,9218)]),([1,2,4,127],13,7,[(3,2561),(7,10497),(8,13825),(124,9986)]),([1,2,4,142],12,8,[]),([1,2,4,149],13,7,[(8,14081),(51,15873),(124,11522),(166,18433)]),([1,2,4,165],13,7,[(8,14337),(83,3587),(124,12034),(166,18689)]),([1,2,4,166],16,4,[(3,2817),(6,6012),(8,14593),(51,16129),(83,4221),(85,9146),(107,17409),(124,12290),(125,17921),(149,18433),(165,18689),(170,18945),(177,19201)]),([1,2,4,167],12,8,[]),([1,2,4,168],12,8,[]),([1,2,4,170],13,7,[(8,14849),(85,17153),(124,12546),(166,18945)]),([1,2,4,177],13,7,[(8,15105),(107,17665),(124,13058),(166,19201)]),([1,2,4,186],13,7,[(3,3073),(8,15361),(124,13314),(125,18177)]),([1,2,4,187],12,8,[(124,13826)]),([1,2,4,198],12,8,[(124,14082)]),([1,2,4,200],12,8,[]),([1,2,4,212],12,8,[(124,15106)]),([1,2,4,214],12,8,[(8,15617)]),([1,2,5,126],12,8,[(4,9729),(63,16021)]),([1,2,6,8],12,8,[(3,3329),(4,1916)]),([1,2,6,12],12,8,[(3,3585),(4,3964)]),([1,2,6,125],13,7,[(3,4097),(4,7804),(124,1026),(186,19457)]),([1,2,7,127],12,8,[(4,10497),(187,17841)]),([1,2,8,16],12,8,[(4,10753)]),([1,2,8,85],12,8,[(4,12289),(166,19642)]),([1,2,8,166],12,8,[(4,14593),(83,4989),(85,19642)]),([1,2,51,149],12,8,[(4,15873),(198,9854)]),([1,2,62,83],12,8,[(124,12292),(165,4355),(166,6781)]),([1,2,62,125],12,8,[(3,5377),(124,1794),(186,19713)]),([1,2,62,165],12,8,[(83,4355),(124,14596)]),([1,2,62,186],12,8,[(124,772),(125,19713)]),([1,2,83,85],13,7,[(4,16385),(124,18946),(165,3331),(166,2173)]),([1,2,83,125],12,8,[(3,6145),(4,16641),(124,2818),(166,5757)]),([1,2,85,166],15,5,[(4,9146),(8,19642),(83,2173),(124,17154),(165,19898),(170,18362)]),([1,2,85,170],12,8,[(4,17153),(166,18362)]),([1,2,107,177],12,8,[(4,17665),(212,10623)]),([1,2,125,166],12,8,[(3,8705),(4,17921),(83,5757),(124,1538)]),([1,2,165,166],13,7,[(4,18689),(83,259),(85,19898),(124,16386)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(83,1025),(85,1281),(124,1537),(125,1793),(166,2049),(186,2305)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,2561),(16,2817),(85,3073),(124,3329),(125,3585),(166,3841),(186,4097)]),([1,2,3,4,12],21,9,[(6,769),(8,2561),(125,4353)]),([1,2,3,4,83],21,9,[(6,1025),(124,4865),(125,5121),(166,5377)]),([1,2,3,4,85],21,9,[(6,1281),(8,3073),(125,5633),(166,5889)]),([1,2,3,4,124],24,6,[(6,1537),(8,3329),(62,4609),(83,4865),(125,514),(166,6401),(186,6657)]),([1,2,3,4,125],25,5,[(6,1793),(8,3585),(12,4353),(83,5121),(85,5633),(93,6145),(124,514),(126,6913),(127,7169),(166,7425),(186,7681)]),([1,2,3,4,126],20,10,[(125,6913)]),([1,2,3,4,127],20,10,[(125,7169)]),([1,2,3,4,166],22,8,[(6,2049),(8,3841),(83,5377),(85,5889),(124,6401),(125,7425)]),([1,2,3,4,186],21,9,[(6,2305),(8,4097),(124,6657),(125,7681)]),([1,2,3,6,8],21,9,[(4,513),(12,7937),(125,8193)]),([1,2,3,6,12],22,8,[(4,769),(8,7937),(125,8705)]),([1,2,3,6,124],22,8,[(4,1537),(125,770),(186,9473)]),([1,2,3,6,125],25,5,[(4,1793),(8,8193),(9,8449),(12,8705),(64,8961),(100,9217),(124,770),(128,5459),(142,9729),(186,9985)]),([1,2,3,6,186],21,9,[(4,2305),(124,9473),(125,9985)]),([1,2,3,8,125],20,10,[(4,3585),(6,8193),(186,10241)]),([1,2,3,12,125],20,10,[(4,4353),(6,8705)]),([1,2,3,62,124],22,8,[(4,4609),(125,1538),(186,2564)]),([1,2,3,62,125],20,10,[(124,1538),(186,10753)]),([1,2,3,64,125],20,10,[(6,8961),(186,6054)]),([1,2,3,83,124],21,9,[(4,4865),(125,2050),(165,8451),(166,11009)]),([1,2,3,83,125],20,10,[(4,5121),(124,2050)]),([1,2,3,83,166],20,10,[(4,5377),(124,11009)]),([1,2,3,93,125],20,10,[(4,6145),(124,2306),(186,11521)]),([1,2,3,100,125],20,10,[(6,9217),(186,11777)]),([1,2,3,124,165],20,10,[(83,8451),(125,1026)]),([1,2,3,124,166],20,10,[(4,6401),(83,11009),(125,1282)]),([1,2,3,124,186],22,8,[(4,6657),(6,9473),(62,2564),(93,11265),(125,1794)]),([1,2,3,125,126],20,10,[(4,6913),(124,2)]),([1,2,3,125,127],20,10,[(4,7169),(124,258)]),([1,2,3,125,142],20,10,[(6,9729),(186,12033)]),([1,2,3,125,166],20,10,[(4,7425),(124,1282)]),([1,2,3,125,186],25,5,[(4,7681),(6,9985),(8,10241),(32,10497),(62,10753),(64,6054),(93,11521),(100,11777),(124,1794),(128,11091),(142,12033)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,124],20,10,[]),([1,2,4,5,126],20,10,[]),([1,2,4,7,8],21,9,[]),([1,2,4,7,124],20,10,[]),([1,2,4,7,127],20,10,[]),([1,2,4,8,16],24,6,[(3,2817),(6,3452),(12,4670),(32,12289),(85,12545),(93,12801),(124,12290),(125,13057),(166,13313),(170,13569),(186,13825)]),([1,2,4,8,24],20,10,[]),([1,2,4,8,32],20,10,[(16,12289)]),([1,2,4,8,51],21,9,[]),([1,2,4,8,62],20,10,[(124,12292)]),([1,2,4,8,83],22,8,[(85,14081),(124,13314),(166,8829)]),([1,2,4,8,85],24,6,[(3,3073),(6,6524),(16,12545),(83,14081),(93,14337),(124,13570),(166,10170),(170,11613)]),([1,2,4,8,93],21,9,[(16,12801),(85,14337),(124,13826),(170,14593)]),([1,2,4,8,102],20,10,[]),([1,2,4,8,107],21,9,[]),([1,2,4,8,125],22,8,[(3,3585),(6,6780),(16,13057),(124,2818),(186,14849)]),([1,2,4,8,126],20,10,[]),([1,2,4,8,127],20,10,[]),([1,2,4,8,149],20,10,[]),([1,2,4,8,165],20,10,[]),([1,2,4,8,166],24,6,[(3,3841),(6,4988),(16,13313),(83,8829),(85,10170),(124,12546),(170,15105)]),([1,2,4,8,170],22,8,[(16,13569),(85,11613),(93,14593),(124,12802),(166,15105)]),([1,2,4,8,177],20,10,[]),([1,2,4,8,186],21,9,[(3,4097),(16,13825),(124,13058),(125,14849)]),([1,2,4,8,214],20,10,[]),([1,2,4,51,149],20,10,[]),([1,2,4,51,166],20,10,[(85,11962)]),([1,2,4,83,85],22,8,[(8,14081),(124,15106),(165,7939),(166,1917),(170,15361)]),([1,2,4,83,125],20,10,[(3,5121),(124,3842),(166,9085)]),([1,2,4,85,125],20,10,[(3,5633),(166,10682)]),([1,2,4,85,170],22,8,[(8,11613),(83,15361),(93,15617),(124,14594),(166,7866)]),([1,2,4,107,166],20,10,[(85,12218)]),([1,2,4,107,177],20,10,[]),([1,2,4,125,166],21,9,[(3,7425),(83,9085),(85,10682),(124,3074)]),([1,2,4,125,186],22,8,[(3,7681),(6,11388),(8,14849),(93,15701),(124,3586)]),([1,2,4,149,166],20,10,[(83,9341)]),([1,2,4,165,166],21,9,[(83,771),(85,10938),(124,14082)]),([1,2,4,166,170],21,9,[(8,15105),(83,8317),(85,7866),(124,14338)]),([1,2,4,166,177],20,10,[(83,9853)]),([1,2,6,125,186],21,9,[(3,9985),(4,11388),(124,4354)]),([1,2,62,125,186],21,9,[(3,10753),(93,15445),(124,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(85,513),(124,769),(125,1025),(166,1281),(186,1537)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1793),(124,2049),(125,2305)]),([1,2,3,4,6,83],30,12,[]),([1,2,3,4,6,85],30,12,[(8,513)]),([1,2,3,4,6,124],33,9,[(8,769),(12,2049),(125,2)]),([1,2,3,4,6,125],36,6,[(8,1025),(12,2305),(124,2),(128,2561),(166,2817),(186,3073)]),([1,2,3,4,6,166],31,11,[(8,1281),(125,2817)]),([1,2,3,4,6,186],31,11,[(8,1537),(125,3073)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],31,11,[(6,257)]),([1,2,3,4,8,85],31,11,[(6,513),(166,3329)]),([1,2,3,4,8,124],32,10,[(6,769),(125,258)]),([1,2,3,4,8,125],33,9,[(6,1025),(124,258),(186,3585)]),([1,2,3,4,8,166],31,11,[(6,1281),(85,3329)]),([1,2,3,4,8,186],30,12,[(6,1537),(125,3585)]),([1,2,3,4,12,125],31,11,[(6,2305)]),([1,2,3,4,62,124],31,11,[(125,770)]),([1,2,3,4,83,124],31,11,[(125,1282),(166,3841)]),([1,2,3,4,83,125],30,12,[(124,1282)]),([1,2,3,4,83,166],31,11,[(85,2685),(124,3841)]),([1,2,3,4,85,125],30,12,[]),([1,2,3,4,85,166],31,11,[(8,3329),(83,2685)]),([1,2,3,4,93,125],30,12,[(124,1538),(186,4097)]),([1,2,3,4,124,166],31,11,[(83,3841),(125,514)]),([1,2,3,4,124,186],31,11,[(125,1026)]),([1,2,3,4,125,126],30,12,[]),([1,2,3,4,125,127],30,12,[]),([1,2,3,4,125,166],31,11,[(6,2817),(124,514)]),([1,2,3,4,125,186],34,8,[(6,3073),(8,3585),(93,4097),(124,1026)]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,125],31,11,[(4,1025),(186,4353)]),([1,2,3,6,9,125],30,12,[]),([1,2,3,6,12,125],33,9,[(4,2305),(124,1794),(186,4609)]),([1,2,3,6,64,125],30,12,[(186,3494)]),([1,2,3,6,100,125],30,12,[]),([1,2,3,6,124,186],30,12,[(125,2306)]),([1,2,3,6,125,142],30,12,[]),([1,2,3,6,125,186],35,7,[(4,3073),(8,4353),(12,4609),(64,3494),(93,4865),(124,2306),(128,3923)]),([1,2,3,8,125,186],30,12,[(4,3585),(6,4353)]),([1,2,3,32,125,186],30,12,[]),([1,2,3,62,125,186],31,11,[(124,4)]),([1,2,3,83,124,166],30,12,[(4,3841)]),([1,2,3,93,124,186],30,12,[(125,3074)]),([1,2,3,93,125,186],33,9,[(4,4097),(6,4865),(124,3074)]),([1,2,3,100,125,186],30,12,[]),([1,2,3,125,142,186],30,12,[]),([1,2,4,8,16,32],31,11,[]),([1,2,4,8,16,85],32,10,[(166,4794),(170,4957)]),([1,2,4,8,16,93],30,12,[]),([1,2,4,8,16,125],30,12,[]),([1,2,4,8,16,166],31,11,[(85,4794)]),([1,2,4,8,16,170],31,11,[(85,4957)]),([1,2,4,8,16,186],30,12,[]),([1,2,4,8,83,85],31,11,[(166,2429)]),([1,2,4,8,85,93],30,12,[(166,4538),(170,4189)]),([1,2,4,8,93,170],30,12,[(85,4189)]),([1,2,4,8,125,186],30,12,[(3,3585)]),([1,2,4,8,166,170],31,11,[(85,3258)]),([1,2,4,83,85,170],30,12,[(166,1149)]),([1,2,4,85,93,170],30,12,[(8,4189),(166,3770)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger247_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(125,513)]),([1,2,3,4,6,8,16],43,13,[(12,1)]),([1,2,3,4,6,8,85],42,14,[]),([1,2,3,4,6,8,124],43,13,[(125,2)]),([1,2,3,4,6,8,125],46,10,[(12,513),(124,2),(186,769)]),([1,2,3,4,6,8,166],42,14,[]),([1,2,3,4,6,8,186],42,14,[(125,769)]),([1,2,3,4,6,12,24],42,14,[(8,257)]),([1,2,3,4,6,12,124],42,14,[(125,258)]),([1,2,3,4,6,12,125],46,10,[(8,513),(124,258),(186,1025)]),([1,2,3,4,6,125,128],42,14,[]),([1,2,3,4,6,125,166],42,14,[]),([1,2,3,4,6,125,186],46,10,[(8,769),(12,1025),(124,514)]),([1,2,3,4,8,85,166],42,14,[]),([1,2,3,4,8,125,186],43,13,[(6,769)]),([1,2,3,4,83,124,166],42,14,[]),([1,2,3,4,93,125,186],43,13,[(124,770)]),([1,2,3,6,8,125,186],42,14,[(4,769)]),([1,2,3,6,12,125,186],43,13,[(4,1025)]),([1,2,3,6,93,125,186],43,13,[(124,1026)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals247 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,125],2,2),([1,2,3,4,6,8,125,186],0,4),([1,2,3,4,6,12,125,186],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows247 : ℕ → List (List ℕ)
  | 1 => ledger247_1.map Prod.fst
  | 2 => ledger247_2.map Prod.fst
  | 3 => ledger247_3.map Prod.fst
  | 4 => ledger247_4.map Prod.fst
  | 5 => ledger247_5.map Prod.fst
  | 6 => ledger247_6.map Prod.fst
  | 7 => ledger247_7.map Prod.fst
  | 8 => terminals247.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse247_ok : InverseCheck 247 inverse247 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights247_ok : WeightCheck 247 inverse247 weights247 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal247_ok : (terminals247.all (checkSpecialTerminal 247)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers247_ok : ∀ n : Fin 9, ((rows247 n.val).all (checkSpecialMembers 247)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_1_0 : (((ledger247_1.drop 0).take 12).all (fastCheckPlan 247 1 inverse247 weights247 (rows247 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_1_ok : ledger247_1.all (fastCheckPlan 247 1 inverse247 weights247 (rows247 2)) = true := by
  conv_lhs => rw [show ledger247_1 = ((ledger247_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted247_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_2_0 : (((ledger247_2.drop 0).take 12).all (fastCheckPlan 247 2 inverse247 weights247 (rows247 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_2_ok : ledger247_2.all (fastCheckPlan 247 2 inverse247 weights247 (rows247 3)) = true := by
  conv_lhs => rw [show ledger247_2 = ((ledger247_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted247_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_3_0 : (((ledger247_3.drop 0).take 12).all (fastCheckPlan 247 3 inverse247 weights247 (rows247 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_3_1 : (((ledger247_3.drop 12).take 12).all (fastCheckPlan 247 3 inverse247 weights247 (rows247 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_3_2 : (((ledger247_3.drop 24).take 12).all (fastCheckPlan 247 3 inverse247 weights247 (rows247 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_3_ok : ledger247_3.all (fastCheckPlan 247 3 inverse247 weights247 (rows247 4)) = true := by
  conv_lhs => rw [show ledger247_3 = ((ledger247_3.drop 0).take 12) ++ ((ledger247_3.drop 12).take 12) ++ ((ledger247_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted247_3_0,accepted247_3_1,accepted247_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_4_0 : (((ledger247_4.drop 0).take 12).all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_4_1 : (((ledger247_4.drop 12).take 12).all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_4_2 : (((ledger247_4.drop 24).take 12).all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_4_3 : (((ledger247_4.drop 36).take 12).all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_4_4 : (((ledger247_4.drop 48).take 12).all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_4_5 : (((ledger247_4.drop 60).take 12).all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_4_ok : ledger247_4.all (fastCheckPlan 247 4 inverse247 weights247 (rows247 5)) = true := by
  conv_lhs => rw [show ledger247_4 = ((ledger247_4.drop 0).take 12) ++ ((ledger247_4.drop 12).take 12) ++ ((ledger247_4.drop 24).take 12) ++ ((ledger247_4.drop 36).take 12) ++ ((ledger247_4.drop 48).take 12) ++ ((ledger247_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted247_4_0,accepted247_4_1,accepted247_4_2,accepted247_4_3,accepted247_4_4,accepted247_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_0 : (((ledger247_5.drop 0).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_1 : (((ledger247_5.drop 12).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_2 : (((ledger247_5.drop 24).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_3 : (((ledger247_5.drop 36).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_4 : (((ledger247_5.drop 48).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_5 : (((ledger247_5.drop 60).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_5_6 : (((ledger247_5.drop 72).take 12).all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_5_ok : ledger247_5.all (fastCheckPlan 247 5 inverse247 weights247 (rows247 6)) = true := by
  conv_lhs => rw [show ledger247_5 = ((ledger247_5.drop 0).take 12) ++ ((ledger247_5.drop 12).take 12) ++ ((ledger247_5.drop 24).take 12) ++ ((ledger247_5.drop 36).take 12) ++ ((ledger247_5.drop 48).take 12) ++ ((ledger247_5.drop 60).take 12) ++ ((ledger247_5.drop 72).take 12) from rfl]
  simp only [List.all_append,accepted247_5_0,accepted247_5_1,accepted247_5_2,accepted247_5_3,accepted247_5_4,accepted247_5_5,accepted247_5_6,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_6_0 : (((ledger247_6.drop 0).take 12).all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_6_1 : (((ledger247_6.drop 12).take 12).all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_6_2 : (((ledger247_6.drop 24).take 12).all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_6_3 : (((ledger247_6.drop 36).take 12).all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_6_4 : (((ledger247_6.drop 48).take 12).all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_6_5 : (((ledger247_6.drop 60).take 12).all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_6_ok : ledger247_6.all (fastCheckPlan 247 6 inverse247 weights247 (rows247 7)) = true := by
  conv_lhs => rw [show ledger247_6 = ((ledger247_6.drop 0).take 12) ++ ((ledger247_6.drop 12).take 12) ++ ((ledger247_6.drop 24).take 12) ++ ((ledger247_6.drop 36).take 12) ++ ((ledger247_6.drop 48).take 12) ++ ((ledger247_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted247_6_0,accepted247_6_1,accepted247_6_2,accepted247_6_3,accepted247_6_4,accepted247_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_7_0 : (((ledger247_7.drop 0).take 12).all (fastCheckPlan 247 7 inverse247 weights247 (rows247 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted247_7_1 : (((ledger247_7.drop 12).take 12).all (fastCheckPlan 247 7 inverse247 weights247 (rows247 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage247_7_ok : ledger247_7.all (fastCheckPlan 247 7 inverse247 weights247 (rows247 8)) = true := by
  conv_lhs => rw [show ledger247_7 = ((ledger247_7.drop 0).take 12) ++ ((ledger247_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted247_7_0,accepted247_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_1_ok (r : List ℕ) (hr : r ∈ rows247 1) :
    ∃ p t s, fastCheckPlan 247 1 inverse247 weights247 (rows247 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_2_ok (r : List ℕ) (hr : r ∈ rows247 2) :
    ∃ p t s, fastCheckPlan 247 2 inverse247 weights247 (rows247 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_3_ok (r : List ℕ) (hr : r ∈ rows247 3) :
    ∃ p t s, fastCheckPlan 247 3 inverse247 weights247 (rows247 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_4_ok (r : List ℕ) (hr : r ∈ rows247 4) :
    ∃ p t s, fastCheckPlan 247 4 inverse247 weights247 (rows247 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_5_ok (r : List ℕ) (hr : r ∈ rows247 5) :
    ∃ p t s, fastCheckPlan 247 5 inverse247 weights247 (rows247 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_6_ok (r : List ℕ) (hr : r ∈ rows247 6) :
    ∃ p t s, fastCheckPlan 247 6 inverse247 weights247 (rows247 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps247_7_ok (r : List ℕ) (hr : r ∈ rows247 7) :
    ∃ p t s, fastCheckPlan 247 7 inverse247 weights247 (rows247 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage247_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial247 : NumericSpecialCertificate 247 inverse247 weights247 rows247 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers247_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps247_1_ok r hr
    · exact steps247_2_ok r hr
    · exact steps247_3_ok r hr
    · exact steps247_4_ok r hr
    · exact steps247_5_ok r hr
    · exact steps247_6_ok r hr
    · exact steps247_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal247_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special247 (hc : (247:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 247 (coefUnits8 247 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 247) hc inverse247_ok weights247_ok certSpecial247⟩
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inverse253 : ℕ := 1899859192886964240248406458544116770427854266986534731447407016485544509669002606016516448605550593807624200173841803216120692830959038266912022331650891458699649094237589980803484274038348583663097502318727966770564186972442773703066858155418774153005402590703504980742912799848140483134206328143020565630422373138024748870471318272148522757909795950866696032611557127981112186305429730993745815354737478793787259985149269798960310311086140557026898001980887257702989146243917716746632417215872616947301018089595810495259280835156374724793050424966583546599859978425813584075923496415496897465073788654649600
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def weights253 : ℕ := 4258653437699708655000314696852011689153294086323385541027102043135141014458812923177967719961960210574961094926497000928175756162867135827336311791355704333665360395691535005303095627837314755059309294364601578174974304728521632795317738059369994319452943897580318321031858982519839641522513196613502647294464230300055727055416037945565724192268509247418138870925754691599697223357154808248637813983675615605485114783962232978934108150780283214768101569311722248347229277271781325387193871240020306067180930663837313119274229775466496
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_1 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1],0,2,[(2,1),(3,257),(4,513),(64,769),(85,1025),(127,2),(128,1109),(169,259),(170,832),(190,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_2 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2],4,2,[(3,1),(4,257),(5,513),(6,769),(7,1025),(8,1281),(37,1537),(51,1793),(64,2049),(65,2305),(85,2561),(86,2817),(87,3073),(102,3329),(109,3585),(127,258),(128,3841),(129,4097),(130,4353),(153,4609),(169,4865),(170,5121),(171,5377),(181,5633),(190,5889),(191,6145),(204,6401),(218,6657)]),([1,3],2,4,[(2,1),(4,6913),(6,5033),(64,7169),(127,770),(128,2645)]),([1,4],2,4,[(2,257),(3,6913),(8,6078),(127,1282),(170,7232)]),([1,64],2,4,[(2,2049),(3,7169),(32,3159),(127,3842),(128,5290),(190,6916)]),([1,85],2,4,[(2,2561),(127,5122),(169,3),(170,3968)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_3 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3],8,4,[(4,1),(6,257),(8,513),(64,769),(85,1025),(127,1281),(128,1537),(170,1793)]),([1,2,4],10,2,[(3,1),(5,2049),(6,1407),(7,2305),(8,2561),(10,2817),(12,3073),(14,3329),(16,3585),(32,3841),(37,4097),(51,4353),(53,4609),(64,4865),(65,5121),(74,5377),(85,5633),(86,5889),(87,6145),(89,6401),(95,6657),(102,6913),(109,7169),(127,2562),(128,7425),(129,7681),(130,7937),(153,8193),(155,8449),(169,8705),(170,8961),(171,9217),(172,9473),(174,9729),(181,9985),(183,10241),(190,10497),(191,10753),(204,11009),(218,11265)]),([1,2,5],6,6,[(4,2049),(127,2818),(129,11521)]),([1,2,6],7,5,[(3,257),(4,1407),(8,11777),(12,12033),(127,3074),(128,12289)]),([1,2,7],6,6,[(4,2305),(127,3330),(130,12545)]),([1,2,8],7,5,[(3,513),(4,2561),(6,11777),(16,12801),(87,13057),(127,3586),(170,13313)]),([1,2,37],6,6,[(4,4097),(127,5378)]),([1,2,51],6,6,[(4,4353),(102,11649),(127,6914)]),([1,2,64],7,5,[(3,769),(4,4865),(32,13569),(127,7426),(128,13825),(190,14081)]),([1,2,65],6,6,[(4,5121),(127,7938),(130,14337)]),([1,2,85],8,4,[(3,1025),(4,5633),(87,14593),(127,8962),(128,14849),(169,259),(170,1664),(190,15105)]),([1,2,86],6,6,[(4,5889),(127,9474)]),([1,2,87],7,5,[(4,6145),(8,13057),(85,14593),(127,9730),(170,13888),(174,13600)]),([1,2,102],6,6,[(4,6913),(51,11649),(127,11010),(204,15361)]),([1,2,109],6,6,[(4,7169),(127,11266),(181,12674),(218,14401)]),([1,2,128],8,4,[(3,1537),(4,7425),(6,12289),(64,13825),(85,14849),(127,2),(170,15617),(190,15873)]),([1,2,129],6,6,[(4,7681),(5,11521),(127,2050),(191,15462)]),([1,2,130],6,6,[(4,7937),(7,12545),(65,14337),(127,2306)]),([1,2,153],6,6,[(4,8193),(127,4610)]),([1,2,169],7,5,[(4,8705),(85,259),(127,5634),(170,16129),(190,16385),(211,12038)]),([1,2,170],8,4,[(3,1793),(4,8961),(8,13313),(85,1664),(87,13888),(127,6146),(128,15617),(169,16129)]),([1,2,171],6,6,[(4,9217),(127,6402)]),([1,2,181],6,6,[(4,9985),(109,12674),(127,7170)]),([1,2,190],7,5,[(4,10497),(64,14081),(85,15105),(95,12808),(127,2564),(128,15873),(169,16385)]),([1,2,191],6,6,[(4,10753),(127,7682),(129,15462)]),([1,2,204],6,6,[(4,11009),(102,15361),(127,8450)]),([1,2,218],6,6,[(4,11265),(109,14401),(127,10242)]),([1,3,4],6,6,[(2,1),(6,16297),(8,14270),(127,11778),(128,14677)]),([1,3,64],6,6,[(2,769),(6,16553),(32,13143),(127,12290),(128,9130)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_4 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4],16,4,[(5,1),(6,257),(7,513),(8,769),(12,1025),(64,1281),(85,1537),(87,1793),(127,2049),(128,2305),(129,2561),(130,2817),(170,3073)]),([1,2,3,6],15,5,[(4,257),(8,3329),(12,3585),(64,3841),(127,4097),(128,4353)]),([1,2,3,8],12,8,[(4,769),(6,3329),(128,4609)]),([1,2,3,64],13,7,[(4,1281),(6,3841),(127,5633),(128,5889)]),([1,2,3,85],12,8,[(4,1537),(127,6145),(128,6401),(170,6657)]),([1,2,3,127],15,5,[(4,2049),(6,4097),(64,5633),(85,6145),(128,258),(169,6913),(170,7169),(190,7425)]),([1,2,3,128],16,4,[(4,2305),(6,4353),(8,4609),(12,4865),(32,5121),(37,5377),(64,5889),(85,6401),(127,258),(129,7681),(130,7937),(131,6741),(153,8193),(170,8449),(190,8705),(192,8961)]),([1,2,3,170],12,8,[(4,3073),(85,6657),(127,7169),(128,8449)]),([1,2,4,5],13,7,[(3,1),(8,9217),(127,9473),(129,9729)]),([1,2,4,7],13,7,[(3,513),(8,9985),(127,10241),(130,10497)]),([1,2,4,8],17,3,[(3,769),(5,9217),(6,2175),(7,9985),(10,9599),(12,7614),(14,10367),(16,10753),(24,11009),(32,11265),(64,11521),(85,11777),(87,12033),(95,12289),(102,12545),(109,12801),(127,10754),(128,13057),(129,13313),(130,13569),(155,13825),(169,14081),(170,14337),(174,14593),(183,14849),(190,15105),(204,15361),(218,15617)]),([1,2,4,10],12,8,[(8,9599)]),([1,2,4,12],13,7,[(3,1025),(6,4223),(8,7614),(127,11010)]),([1,2,4,14],12,8,[(8,10367)]),([1,2,4,16],13,7,[(8,10753),(127,11266)]),([1,2,4,32],12,8,[(8,11265),(127,11522)]),([1,2,4,37],12,8,[]),([1,2,4,51],12,8,[(127,12546)]),([1,2,4,53],12,8,[]),([1,2,4,64],13,7,[(3,1281),(8,11521),(127,13058),(128,15873)]),([1,2,4,65],12,8,[(127,13570)]),([1,2,4,74],12,8,[]),([1,2,4,85],15,5,[(3,1537),(6,7039),(8,11777),(87,16129),(127,14338),(128,16385),(169,3587),(170,4480)]),([1,2,4,86],12,8,[]),([1,2,4,87],15,5,[(3,1793),(6,7295),(8,12033),(85,16129),(127,14594),(128,16641),(170,5952),(174,16897)]),([1,2,4,89],12,8,[]),([1,2,4,95],12,8,[(8,12289),(127,15106)]),([1,2,4,102],13,7,[(8,12545),(127,15362),(170,17153),(204,17409)]),([1,2,4,109],13,7,[(8,12801),(127,15618),(170,17665),(218,17921)]),([1,2,4,128],15,5,[(3,2305),(6,5759),(8,13057),(64,15873),(85,16385),(87,16641),(127,770),(170,18177)]),([1,2,4,129],13,7,[(3,2561),(5,9729),(8,13313),(127,9218)]),([1,2,4,130],13,7,[(3,2817),(7,10497),(8,13569),(127,9986)]),([1,2,4,153],12,8,[]),([1,2,4,155],12,8,[(8,13825)]),([1,2,4,169],13,7,[(8,14081),(85,3587),(127,11778),(170,18433)]),([1,2,4,170],16,4,[(3,3073),(6,6271),(8,14337),(85,4480),(87,5952),(102,17153),(109,17665),(127,12034),(128,18177),(169,18433),(174,18689),(204,18945),(218,19201)]),([1,2,4,171],12,8,[]),([1,2,4,172],12,8,[]),([1,2,4,174],13,7,[(8,14593),(87,16897),(127,12290),(170,18689)]),([1,2,4,181],12,8,[(127,12802)]),([1,2,4,183],12,8,[(8,14849)]),([1,2,4,190],13,7,[(8,15105),(127,10756)]),([1,2,4,191],12,8,[(127,13314)]),([1,2,4,204],13,7,[(8,15361),(102,17409),(127,13826),(170,18945)]),([1,2,4,218],13,7,[(8,15617),(109,17921),(127,14850),(170,19201)]),([1,2,5,129],12,8,[(4,9729),(191,17510)]),([1,2,6,8],12,8,[(3,3329),(4,2175)]),([1,2,6,12],12,8,[(3,3585),(4,4223)]),([1,2,6,128],13,7,[(3,4353),(4,5759),(64,19457),(127,1026)]),([1,2,7,130],12,8,[(4,10497),(65,18029)]),([1,2,8,16],12,8,[(4,10753)]),([1,2,8,87],12,8,[(4,12033),(170,19520)]),([1,2,8,170],12,8,[(4,14337),(85,4992),(87,19520)]),([1,2,32,64],12,8,[(127,15874),(128,16983)]),([1,2,64,128],15,5,[(3,5889),(4,15873),(6,19457),(32,16983),(127,2306),(190,19713)]),([1,2,64,190],12,8,[(127,772),(128,19713)]),([1,2,65,130],12,8,[(7,18029),(127,10498)]),([1,2,85,87],13,7,[(4,16129),(127,18690),(169,3331),(170,2432)]),([1,2,85,128],12,8,[(3,6401),(4,16385),(127,3074),(170,9088)]),([1,2,85,190],12,8,[(127,12036),(169,3843),(170,5248)]),([1,2,102,204],12,8,[(4,17409),(51,9857)]),([1,2,128,170],12,8,[(3,8449),(4,18177),(85,9088),(127,1794)]),([1,2,128,190],12,8,[(3,8705),(64,19713),(127,2050)]),([1,2,169,170],13,7,[(4,18433),(85,259),(87,19776),(127,16130)]),([1,2,169,190],12,8,[(85,3843),(127,14340)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_5 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5],20,10,[(6,1)]),([1,2,3,4,6],25,5,[(5,1),(7,257),(8,513),(12,769),(64,1025),(85,1281),(87,1537),(127,1793),(128,2049),(170,2305)]),([1,2,3,4,7],20,10,[(6,257)]),([1,2,3,4,8],24,6,[(6,513),(12,2561),(16,2817),(64,3073),(87,3329),(127,3585),(128,3841),(170,4097)]),([1,2,3,4,12],21,9,[(6,769),(8,2561),(128,4353)]),([1,2,3,4,64],21,9,[(6,1025),(8,3073),(127,4865),(128,5121)]),([1,2,3,4,85],21,9,[(6,1281),(127,5377),(128,5633),(170,5889)]),([1,2,3,4,87],21,9,[(6,1537),(8,3329),(128,6145),(170,6401)]),([1,2,3,4,127],24,6,[(6,1793),(8,3585),(64,4865),(85,5377),(128,514),(170,6657),(190,6913)]),([1,2,3,4,128],25,5,[(6,2049),(8,3841),(12,4353),(32,4609),(64,5121),(85,5633),(87,6145),(127,514),(129,7169),(130,7425),(170,7681)]),([1,2,3,4,129],20,10,[(128,7169)]),([1,2,3,4,130],20,10,[(128,7425)]),([1,2,3,4,170],22,8,[(6,2305),(8,4097),(85,5889),(87,6401),(127,6657),(128,7681)]),([1,2,3,6,8],21,9,[(4,513),(12,7937),(128,8193)]),([1,2,3,6,12],22,8,[(4,769),(8,7937),(128,8705)]),([1,2,3,6,64],21,9,[(4,1025),(127,9217),(128,9473)]),([1,2,3,6,127],22,8,[(4,1793),(64,9217),(128,770)]),([1,2,3,6,128],25,5,[(4,2049),(8,8193),(9,8449),(12,8705),(37,8961),(64,9473),(127,770),(131,5973),(153,9729),(192,9985)]),([1,2,3,8,128],20,10,[(4,3841),(6,8193),(64,10241)]),([1,2,3,12,128],20,10,[(4,4353),(6,8705)]),([1,2,3,32,128],20,10,[(4,4609),(64,10753),(127,1026)]),([1,2,3,37,128],20,10,[(6,8961),(64,11009)]),([1,2,3,64,127],22,8,[(4,4865),(6,9217),(32,10497),(128,2050),(190,2564)]),([1,2,3,64,128],25,5,[(4,5121),(6,9473),(8,10241),(32,10753),(37,11009),(96,11265),(127,2050),(131,11521),(153,11777),(190,12033),(192,6570)]),([1,2,3,85,127],21,9,[(4,5377),(128,2306),(169,8451),(170,11648)]),([1,2,3,85,128],20,10,[(4,5633),(127,2306)]),([1,2,3,85,170],20,10,[(4,5889),(127,11648)]),([1,2,3,127,169],20,10,[(85,8451),(128,1282)]),([1,2,3,127,170],20,10,[(4,6657),(85,11648),(128,1538)]),([1,2,3,127,190],22,8,[(4,6913),(64,2564),(128,1794)]),([1,2,3,128,129],20,10,[(4,7169),(127,2)]),([1,2,3,128,130],20,10,[(4,7425),(127,258)]),([1,2,3,128,153],20,10,[(6,9729),(64,11777)]),([1,2,3,128,170],20,10,[(4,7681),(127,1538)]),([1,2,3,128,190],20,10,[(64,12033),(127,1794)]),([1,2,3,128,192],20,10,[(6,9985),(64,6570)]),([1,2,4,5,8],21,9,[]),([1,2,4,5,127],20,10,[]),([1,2,4,5,129],20,10,[]),([1,2,4,7,8],21,9,[]),([1,2,4,7,127],20,10,[]),([1,2,4,7,130],20,10,[]),([1,2,4,8,16],24,6,[(3,2817),(6,3711),(12,7102),(32,12289),(64,12545),(87,12801),(95,13057),(127,12290),(128,13313),(170,13569),(174,13825),(190,14081)]),([1,2,4,8,24],20,10,[]),([1,2,4,8,32],21,9,[(16,12289),(127,12546)]),([1,2,4,8,64],21,9,[(3,3073),(16,12545),(127,13314),(128,14337)]),([1,2,4,8,85],22,8,[(87,14593),(127,13570),(170,8832)]),([1,2,4,8,87],24,6,[(3,3329),(6,6783),(16,12801),(85,14593),(95,14849),(127,13826),(170,9536),(174,10784)]),([1,2,4,8,95],21,9,[(16,13057),(87,14849),(127,14082),(174,15105)]),([1,2,4,8,102],20,10,[]),([1,2,4,8,109],20,10,[]),([1,2,4,8,128],22,8,[(3,3841),(6,4991),(16,13313),(64,14337),(127,2818)]),([1,2,4,8,129],20,10,[]),([1,2,4,8,130],20,10,[]),([1,2,4,8,155],20,10,[]),([1,2,4,8,169],20,10,[]),([1,2,4,8,170],24,6,[(3,4097),(6,5503),(16,13569),(85,8832),(87,9536),(127,12802),(174,15361)]),([1,2,4,8,174],22,8,[(16,13825),(87,10784),(95,15105),(127,13058),(170,15361)]),([1,2,4,8,183],20,10,[]),([1,2,4,8,190],21,9,[(16,14081),(127,12292)]),([1,2,4,8,204],21,9,[]),([1,2,4,8,218],21,9,[]),([1,2,4,64,128],22,8,[(3,5121),(6,10623),(8,14337),(32,15617),(127,3842)]),([1,2,4,85,87],22,8,[(8,14593),(127,15362),(169,7939),(170,2176),(174,15873)]),([1,2,4,85,128],20,10,[(3,5633),(127,4098),(170,10112)]),([1,2,4,87,128],20,10,[(3,6145),(170,11328)]),([1,2,4,87,174],22,8,[(8,10784),(85,15873),(95,15648),(127,15106),(170,5184)]),([1,2,4,102,170],20,10,[(85,9856)]),([1,2,4,102,204],20,10,[]),([1,2,4,109,170],20,10,[(85,9088)]),([1,2,4,109,218],20,10,[]),([1,2,4,128,170],21,9,[(3,7681),(85,10112),(87,11328),(127,3330)]),([1,2,4,169,170],21,9,[(85,771),(87,12096),(127,14594)]),([1,2,4,170,174],21,9,[(8,15361),(85,8320),(87,5184),(127,14850)]),([1,2,4,170,204],20,10,[(87,11840)]),([1,2,4,170,218],20,10,[(87,11072)]),([1,2,6,64,128],21,9,[(3,9473),(4,10623),(127,4354)]),([1,2,64,128,190],21,9,[(3,12033),(32,15959),(127,516)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_6 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,5,6],30,12,[]),([1,2,3,4,6,7],30,12,[]),([1,2,3,4,6,8],35,7,[(12,1),(16,257),(64,513),(87,769),(127,1025),(128,1281),(170,1537)]),([1,2,3,4,6,12],34,8,[(8,1),(24,1793),(127,2049),(128,2305)]),([1,2,3,4,6,64],31,11,[(8,513),(128,2561)]),([1,2,3,4,6,85],30,12,[]),([1,2,3,4,6,87],30,12,[(8,769)]),([1,2,3,4,6,127],33,9,[(8,1025),(12,2049),(128,2)]),([1,2,3,4,6,128],36,6,[(8,1281),(12,2305),(64,2561),(127,2),(131,2817),(170,3073)]),([1,2,3,4,6,170],31,11,[(8,1537),(128,3073)]),([1,2,3,4,8,12],31,11,[(6,1)]),([1,2,3,4,8,16],31,11,[(6,257)]),([1,2,3,4,8,64],30,12,[(6,513),(128,3329)]),([1,2,3,4,8,87],31,11,[(6,769),(170,3585)]),([1,2,3,4,8,127],32,10,[(6,1025),(128,258)]),([1,2,3,4,8,128],33,9,[(6,1281),(64,3329),(127,258)]),([1,2,3,4,8,170],31,11,[(6,1537),(87,3585)]),([1,2,3,4,12,128],31,11,[(6,2305)]),([1,2,3,4,32,128],30,12,[(64,3841),(127,514)]),([1,2,3,4,64,127],31,11,[(128,1282)]),([1,2,3,4,64,128],34,8,[(6,2561),(8,3329),(32,3841),(127,1282)]),([1,2,3,4,85,127],31,11,[(128,1538),(170,4097)]),([1,2,3,4,85,128],30,12,[(127,1538)]),([1,2,3,4,85,170],31,11,[(87,2944),(127,4097)]),([1,2,3,4,87,128],30,12,[]),([1,2,3,4,87,170],31,11,[(8,3585),(85,2944)]),([1,2,3,4,127,170],31,11,[(85,4097),(128,770)]),([1,2,3,4,127,190],31,11,[(128,1026)]),([1,2,3,4,128,129],30,12,[]),([1,2,3,4,128,130],30,12,[]),([1,2,3,4,128,170],31,11,[(6,3073),(127,770)]),([1,2,3,6,8,12],30,12,[(4,1)]),([1,2,3,6,8,128],31,11,[(4,1281),(64,4353)]),([1,2,3,6,9,128],30,12,[]),([1,2,3,6,12,128],33,9,[(4,2305),(64,4609),(127,1794)]),([1,2,3,6,37,128],30,12,[]),([1,2,3,6,64,127],30,12,[(128,2306)]),([1,2,3,6,64,128],35,7,[(4,2561),(8,4353),(12,4609),(32,4865),(127,2306),(131,4181),(192,3754)]),([1,2,3,6,128,153],30,12,[]),([1,2,3,6,128,192],30,12,[(64,3754)]),([1,2,3,8,64,128],30,12,[(4,3329),(6,4353)]),([1,2,3,32,64,127],30,12,[(128,2562)]),([1,2,3,32,64,128],33,9,[(4,3841),(6,4865),(127,2562)]),([1,2,3,37,64,128],30,12,[]),([1,2,3,64,96,128],30,12,[]),([1,2,3,64,128,131],30,12,[(6,4181)]),([1,2,3,64,128,153],30,12,[]),([1,2,3,64,128,190],31,11,[(127,4)]),([1,2,4,8,16,32],32,10,[(64,5121),(127,5122)]),([1,2,4,8,16,64],30,12,[(32,5121)]),([1,2,4,8,16,87],32,10,[(170,4672),(174,4896)]),([1,2,4,8,16,95],30,12,[]),([1,2,4,8,16,128],30,12,[]),([1,2,4,8,16,170],31,11,[(87,4672)]),([1,2,4,8,16,174],31,11,[(87,4896)]),([1,2,4,8,16,190],30,12,[(127,5124)]),([1,2,4,8,64,128],30,12,[(3,3329)]),([1,2,4,8,85,87],31,11,[(170,2432)]),([1,2,4,8,87,95],30,12,[(170,4416),(174,3872)]),([1,2,4,8,95,174],30,12,[(87,3872)]),([1,2,4,8,170,174],31,11,[(87,2624)]),([1,2,4,32,64,128],30,12,[(3,3841),(127,3330)]),([1,2,4,85,87,174],30,12,[(170,1408)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ledger253_7 : List (List ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [([1,2,3,4,6,8,12],46,10,[(16,1),(24,257),(128,513)]),([1,2,3,4,6,8,16],43,13,[(12,1)]),([1,2,3,4,6,8,64],42,14,[(128,769)]),([1,2,3,4,6,8,87],42,14,[]),([1,2,3,4,6,8,127],43,13,[(128,2)]),([1,2,3,4,6,8,128],46,10,[(12,513),(64,769),(127,2)]),([1,2,3,4,6,8,170],42,14,[]),([1,2,3,4,6,12,24],42,14,[(8,257)]),([1,2,3,4,6,12,127],42,14,[(128,258)]),([1,2,3,4,6,12,128],46,10,[(8,513),(64,1025),(127,258)]),([1,2,3,4,6,64,128],46,10,[(8,769),(12,1025),(127,514)]),([1,2,3,4,6,128,131],42,14,[]),([1,2,3,4,6,128,170],42,14,[]),([1,2,3,4,8,64,128],43,13,[(6,769)]),([1,2,3,4,8,87,170],42,14,[]),([1,2,3,4,32,64,128],43,13,[(127,770)]),([1,2,3,4,85,127,170],42,14,[]),([1,2,3,6,8,64,128],42,14,[(4,769)]),([1,2,3,6,12,64,128],43,13,[(4,1025)]),([1,2,3,6,32,64,128],43,13,[(127,1026)]),([1,2,4,8,16,32,64],42,14,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminals253 : List (List ℕ × ℕ × ℕ) := [([1,2,3,4,6,8,12,16],3,1),([1,2,3,4,6,8,12,24],4,1),([1,2,3,4,6,8,12,128],2,2),([1,2,3,4,6,8,64,128],0,4),([1,2,3,4,6,12,64,128],1,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows253 : ℕ → List (List ℕ)
  | 1 => ledger253_1.map Prod.fst
  | 2 => ledger253_2.map Prod.fst
  | 3 => ledger253_3.map Prod.fst
  | 4 => ledger253_4.map Prod.fst
  | 5 => ledger253_5.map Prod.fst
  | 6 => ledger253_6.map Prod.fst
  | 7 => ledger253_7.map Prod.fst
  | 8 => terminals253.map Prod.fst
  | _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inverse253_ok : InverseCheck 253 inverse253 := by unfold InverseCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weights253_ok : WeightCheck 253 inverse253 weights253 := by unfold WeightCheck; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal253_ok : (terminals253.all (checkSpecialTerminal 253)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowMembers253_ok : ∀ n : Fin 9, ((rows253 n.val).all (checkSpecialMembers 253)) = true := by decide +kernel
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_1_0 : (((ledger253_1.drop 0).take 12).all (fastCheckPlan 253 1 inverse253 weights253 (rows253 2))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_1_ok : ledger253_1.all (fastCheckPlan 253 1 inverse253 weights253 (rows253 2)) = true := by
  conv_lhs => rw [show ledger253_1 = ((ledger253_1.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted253_1_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_2_0 : (((ledger253_2.drop 0).take 12).all (fastCheckPlan 253 2 inverse253 weights253 (rows253 3))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_2_ok : ledger253_2.all (fastCheckPlan 253 2 inverse253 weights253 (rows253 3)) = true := by
  conv_lhs => rw [show ledger253_2 = ((ledger253_2.drop 0).take 12) from rfl]
  simp only [List.all_append,accepted253_2_0,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_3_0 : (((ledger253_3.drop 0).take 12).all (fastCheckPlan 253 3 inverse253 weights253 (rows253 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_3_1 : (((ledger253_3.drop 12).take 12).all (fastCheckPlan 253 3 inverse253 weights253 (rows253 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_3_2 : (((ledger253_3.drop 24).take 12).all (fastCheckPlan 253 3 inverse253 weights253 (rows253 4))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_3_ok : ledger253_3.all (fastCheckPlan 253 3 inverse253 weights253 (rows253 4)) = true := by
  conv_lhs => rw [show ledger253_3 = ((ledger253_3.drop 0).take 12) ++ ((ledger253_3.drop 12).take 12) ++ ((ledger253_3.drop 24).take 12) from rfl]
  simp only [List.all_append,accepted253_3_0,accepted253_3_1,accepted253_3_2,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_4_0 : (((ledger253_4.drop 0).take 12).all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_4_1 : (((ledger253_4.drop 12).take 12).all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_4_2 : (((ledger253_4.drop 24).take 12).all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_4_3 : (((ledger253_4.drop 36).take 12).all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_4_4 : (((ledger253_4.drop 48).take 12).all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_4_5 : (((ledger253_4.drop 60).take 12).all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_4_ok : ledger253_4.all (fastCheckPlan 253 4 inverse253 weights253 (rows253 5)) = true := by
  conv_lhs => rw [show ledger253_4 = ((ledger253_4.drop 0).take 12) ++ ((ledger253_4.drop 12).take 12) ++ ((ledger253_4.drop 24).take 12) ++ ((ledger253_4.drop 36).take 12) ++ ((ledger253_4.drop 48).take 12) ++ ((ledger253_4.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted253_4_0,accepted253_4_1,accepted253_4_2,accepted253_4_3,accepted253_4_4,accepted253_4_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_0 : (((ledger253_5.drop 0).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_1 : (((ledger253_5.drop 12).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_2 : (((ledger253_5.drop 24).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_3 : (((ledger253_5.drop 36).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_4 : (((ledger253_5.drop 48).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_5 : (((ledger253_5.drop 60).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_5_6 : (((ledger253_5.drop 72).take 12).all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_5_ok : ledger253_5.all (fastCheckPlan 253 5 inverse253 weights253 (rows253 6)) = true := by
  conv_lhs => rw [show ledger253_5 = ((ledger253_5.drop 0).take 12) ++ ((ledger253_5.drop 12).take 12) ++ ((ledger253_5.drop 24).take 12) ++ ((ledger253_5.drop 36).take 12) ++ ((ledger253_5.drop 48).take 12) ++ ((ledger253_5.drop 60).take 12) ++ ((ledger253_5.drop 72).take 12) from rfl]
  simp only [List.all_append,accepted253_5_0,accepted253_5_1,accepted253_5_2,accepted253_5_3,accepted253_5_4,accepted253_5_5,accepted253_5_6,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_6_0 : (((ledger253_6.drop 0).take 12).all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_6_1 : (((ledger253_6.drop 12).take 12).all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_6_2 : (((ledger253_6.drop 24).take 12).all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_6_3 : (((ledger253_6.drop 36).take 12).all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_6_4 : (((ledger253_6.drop 48).take 12).all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_6_5 : (((ledger253_6.drop 60).take 12).all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_6_ok : ledger253_6.all (fastCheckPlan 253 6 inverse253 weights253 (rows253 7)) = true := by
  conv_lhs => rw [show ledger253_6 = ((ledger253_6.drop 0).take 12) ++ ((ledger253_6.drop 12).take 12) ++ ((ledger253_6.drop 24).take 12) ++ ((ledger253_6.drop 36).take 12) ++ ((ledger253_6.drop 48).take 12) ++ ((ledger253_6.drop 60).take 12) from rfl]
  simp only [List.all_append,accepted253_6_0,accepted253_6_1,accepted253_6_2,accepted253_6_3,accepted253_6_4,accepted253_6_5,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_7_0 : (((ledger253_7.drop 0).take 12).all (fastCheckPlan 253 7 inverse253 weights253 (rows253 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted253_7_1 : (((ledger253_7.drop 12).take 12).all (fastCheckPlan 253 7 inverse253 weights253 (rows253 8))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stage253_7_ok : ledger253_7.all (fastCheckPlan 253 7 inverse253 weights253 (rows253 8)) = true := by
  conv_lhs => rw [show ledger253_7 = ((ledger253_7.drop 0).take 12) ++ ((ledger253_7.drop 12).take 12) from rfl]
  simp only [List.all_append,accepted253_7_0,accepted253_7_1,Bool.true_and]
end SunN8

open N8ModularReplay
namespace SunN8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_1_ok (r : List ℕ) (hr : r ∈ rows253 1) :
    ∃ p t s, fastCheckPlan 253 1 inverse253 weights253 (rows253 2) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_1_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_2_ok (r : List ℕ) (hr : r ∈ rows253 2) :
    ∃ p t s, fastCheckPlan 253 2 inverse253 weights253 (rows253 3) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_2_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_3_ok (r : List ℕ) (hr : r ∈ rows253 3) :
    ∃ p t s, fastCheckPlan 253 3 inverse253 weights253 (rows253 4) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_3_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_4_ok (r : List ℕ) (hr : r ∈ rows253 4) :
    ∃ p t s, fastCheckPlan 253 4 inverse253 weights253 (rows253 5) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_4_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_5_ok (r : List ℕ) (hr : r ∈ rows253 5) :
    ∃ p t s, fastCheckPlan 253 5 inverse253 weights253 (rows253 6) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_5_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_6_ok (r : List ℕ) (hr : r ∈ rows253 6) :
    ∃ p t s, fastCheckPlan 253 6 inverse253 weights253 (rows253 7) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_6_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem steps253_7_ok (r : List ℕ) (hr : r ∈ rows253 7) :
    ∃ p t s, fastCheckPlan 253 7 inverse253 weights253 (rows253 8) (r,p,t,s) = true := by
  obtain ⟨⟨x,p,t,s⟩,hmem,he⟩ := List.mem_map.mp hr
  change x = r at he
  subst x
  exact ⟨p,t,s,List.all_eq_true.mp stage253_7_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certSpecial253 : NumericSpecialCertificate 253 inverse253 weights253 rows253 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n _ hn r hr
    exact List.all_eq_true.mp (rowMembers253_ok ⟨n,by omega⟩) r hr
  · intro n h1 h8 r hr
    interval_cases n
    · exact steps253_1_ok r hr
    · exact steps253_2_ok r hr
    · exact steps253_3_ok r hr
    · exact steps253_4_ok r hr
    · exact steps253_5_ok r hr
    · exact steps253_6_ok r hr
    · exact steps253_7_ok r hr
  · intro r hr
    obtain ⟨⟨x,i,k⟩,hmem,he⟩ := List.mem_map.mp hr
    change x = r at he
    subst x
    exact ⟨i,k,List.all_eq_true.mp terminal253_ok _ hmem⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem special253 (hc : (253:ℕ).Coprime 210) :
    ∃ tab, DenseStagesVerified8 253 (coefUnits8 253 hc) tab :=
  ⟨_,specialNumericStageSound (by decide : 8 < 253) hc inverse253_ok weights253_ok certSpecial253⟩
end SunN8

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H2_R1.H1 := by
  apply SunN8.roughSolver_of_replay
  · exact SunN8.genericDenseStages_of_certificates8 SunN8.genParentKeysVerified8
      SunN8.genGrowthKeysVerified8 SunN8.genericGrowthCheckAll
  · intro m _ hc _ h
    simp only [SunN8.ExceptionModuli8, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SunN8.special121 hc
    · exact SunN8.special143 hc
    · exact SunN8.special187 hc
    · exact SunN8.special209 hc
    · exact SunN8.special221 hc
    · exact SunN8.special247 hc
    · exact SunN8.special253 hc
