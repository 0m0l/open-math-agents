import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Distinct subset means for nine and ten points

Source: https://oeis.org/A259544
Credit: @Valdemar1703
The offset-independent test generalizes a forbidden-gap observation by Gemini 4 Neon.

Split after the first five points and translate both blocks separately to start at zero.
After a possible reflection the left block fits in half of the total span.
A subset specified by A on the left and B on the right has mean
(sum A + sum B + t * |B|) / (|A| + |B|) when the right block starts at t.
Two equal slopes and equal intercepts exclude the block pair at every offset.
All remaining collisions have unequal slopes and each rules out just one offset.
The two finite goals ask for coverage of the possible offsets by these crossings.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a259544

-- Existence and span lemmas adapted from our seven/eight-point reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/261216
private lemma extend (s : Finset ℕ) (hs : hasDistinctMeans s) (x : ℕ)
    (hx : (∑ z ∈ s, z) * (s.card + 1) < x) (hxs : x ∉ s) :
    hasDistinctMeans (insert x s) := by
  have bound (u v : Finset ℕ) (hu : u ⊆ insert x s) (hv : v ⊆ insert x s) :
      (∑ z ∈ u.erase x, z) * v.card < x := by
    have hsub : u.erase x ⊆ s := by
      intro z hz
      exact (mem_insert.mp (hu (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    exact lt_of_le_of_lt (Nat.mul_le_mul (sum_le_sum_of_subset hsub)
      ((card_le_card hv).trans_eq (card_insert_of_notMem hxs))) hx
  have sizes (u v : Finset ℕ) (hu : u ⊆ insert x s) (hv : v ⊆ insert x s)
      (hv0 : v.Nonempty) (hxU : x ∈ u)
      (he : (∑ z ∈ u, z) * v.card = (∑ z ∈ v, z) * u.card) :
      x ∈ v ∧ v.card ≤ u.card := by
    have hle : x * v.card ≤ (∑ z ∈ v, z) * u.card := by
      rw [← he]
      exact Nat.mul_le_mul_right _ (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxU)
    have small := bound v u hv hu
    by_cases h : x ∈ v
    · refine ⟨h, ?_⟩
      rw [← add_sum_erase v _ h, add_mul] at hle
      by_contra! hlt
      have hh := Nat.mul_le_mul_left x hlt
      rw [Nat.mul_succ] at hh
      omega
    · rw [erase_eq_of_notMem h] at small
      have hh := Nat.mul_le_mul_left x (card_pos.mpr hv0)
      rw [Nat.mul_one] at hh
      omega
  intro u v hu hv hu0 hv0 he
  by_cases hxU : x ∈ u
  · obtain ⟨hxV, hvu⟩ := sizes u v hu hv hv0 hxU he
    have huv := (sizes v u hv hu hu0 hxV he.symm).2
    have hc := le_antisymm huv hvu
    rw [hc] at he
    have he' := Nat.eq_of_mul_eq_mul_right (card_pos.mpr hv0) he
    rw [← add_sum_erase u _ hxU, ← add_sum_erase v _ hxV] at he'
    have hcu := card_erase_of_mem hxU
    have hcv := card_erase_of_mem hxV
    have same : u.erase x = v.erase x := by
      by_cases hn : (u.erase x).Nonempty
      · have hn' := card_pos.mpr hn
        apply hs
        · exact fun z hz => (mem_insert.mp (hu (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
        · exact fun z hz => (mem_insert.mp (hv (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
        · exact hn
        · exact card_pos.mp (by omega)
        · rw [Nat.add_left_cancel he', hcu, hcv, hc]
      · have hz := not_nonempty_iff_eq_empty.mp hn
        have := card_eq_zero.mpr hz
        exact hz.trans (card_eq_zero.mp (by omega)).symm
    rw [← insert_erase hxU, ← insert_erase hxV, same]
  · have hxV : x ∉ v := fun h => hxU (sizes v u hv hu hu0 h he.symm).1
    exact hs u v (fun z hz => (mem_insert.mp (hu hz)).resolve_left
      (fun heq => hxU (heq ▸ hz))) (fun z hz => (mem_insert.mp (hv hz)).resolve_left
      (fun heq => hxV (heq ▸ hz))) hu0 hv0 he

theorem witnesses (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∀ z ∈ s, 0 < z) ∧ hasDistinctMeans s := by
  induction n with
  | zero =>
    refine ⟨∅, rfl, by simp, ?_⟩
    intro u v hu hv
    simp [subset_empty.mp hu, subset_empty.mp hv]
  | succ n ih =>
    obtain ⟨s, hc, hp, hs⟩ := ih
    let x := (∑ z ∈ s, z) * (s.card + 1) + 1
    have hx : (∑ z ∈ s, z) * (s.card + 1) < x := Nat.lt_succ_self _
    have hxs : x ∉ s := by
      intro h
      have hle : x ≤ ∑ z ∈ s, z := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h
      rw [Nat.mul_succ] at hx
      omega
    refine ⟨insert x s, by rw [card_insert_of_notMem hxs, hc], ?_, extend s hs x hx hxs⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · omega
    · exact hp z hz

private lemma flip (s : Finset ℕ) (c : ℕ) (h : ∀ x ∈ s, x ≤ c) :
    let t := s.image (fun x => c - x)
    t.card = s.card ∧ (∑ x ∈ t, x) + (∑ x ∈ s, x) = s.card * c ∧
      (hasDistinctMeans s → hasDistinctMeans t) := by
  let f := fun x => c - x
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy he
    have := h x hx
    have := h y hy
    dsimp [f] at he
    omega
  have calcSum (u : Finset ℕ) (hu : u ⊆ s) :
      (∑ x ∈ u.image f, x) + (∑ x ∈ u, x) = u.card * c := by
    rw [sum_image (inj.mono (show (↑u : Set ℕ) ⊆ ↑s from hu)), ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ u, c := sum_congr rfl fun x hx => Nat.sub_add_cancel (h x (hu hx))
      _ = _ := by simp
  refine ⟨card_image_of_injOn inj, calcSum s Subset.rfl, ?_⟩
  intro hs u v hu hv hu0 hv0 he
  obtain ⟨a, ha, rfl⟩ := subset_image_iff.mp hu
  obtain ⟨b, hb, rfl⟩ := subset_image_iff.mp hv
  rw [card_image_of_injOn (inj.mono (show (↑a : Set ℕ) ⊆ ↑s from ha)),
      card_image_of_injOn (inj.mono (show (↑b : Set ℕ) ⊆ ↑s from hb))] at he
  have ea := congrArg (fun z => z * b.card) (calcSum a ha)
  have eb := congrArg (fun z => z * a.card) (calcSum b hb)
  change (∑ x ∈ a.image f, x) * b.card = (∑ x ∈ b.image f, x) * a.card at he
  have eq : a = b := by
    apply hs a b ha hb (image_nonempty.mp hu0) (image_nonempty.mp hv0)
    rw [add_mul, he] at ea
    rw [add_mul, show b.card * c * a.card = a.card * c * b.card by ring] at eb
    exact Nat.add_left_cancel (ea.trans eb.symm)
  rw [eq]

private lemma heritable {s t : Finset ℕ} (hs : hasDistinctMeans s) (ht : t ⊆ s) :
    hasDistinctMeans t :=
  fun u v hu hv => hs u v (hu.trans ht) (hv.trans ht)

theorem spread (s : Finset ℕ) (hs : hasDistinctMeans s) (hn : s.Nonempty) :
    ∃ l ∈ s, ∃ m ∈ s, a s.card ≤ m - l + 1 := by
  let l := s.min' hn
  let m := s.max' hn
  have hb (x : ℕ) (hx : x ∈ s) : l ≤ x ∧ x ≤ m :=
    ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  obtain ⟨hc, _, hf⟩ := flip s (m+1) (fun x hx => (hb x hx).2.trans (Nat.le_succ m))
  refine ⟨l, min'_mem _ _, m, max'_mem _ _, Nat.sInf_le ⟨_, hc, ?_, hf hs⟩⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have := hb x hx
  omega


private lemma initial (s : Finset ℕ) (k : ℕ) (hk : k ≤ s.card) :
    ∃ l r : Finset ℕ, l.card = k ∧ l ∪ r = s ∧ ∀ x ∈ l, ∀ y ∈ r, x < y := by
  induction k generalizing s with
  | zero => exact ⟨∅, s, by simp⟩
  | succ k ih =>
    have hn : s.Nonempty := card_pos.mp (by omega)
    let z := s.min' hn
    have hz : z ∈ s := min'_mem s hn
    obtain ⟨l,r,hl,hr,ord⟩ := ih (s.erase z) (by rw [card_erase_of_mem hz]; omega)
    have mem (x : ℕ) (h : x ∈ l ∪ r) : z < x := by
      rw [hr] at h
      exact lt_of_le_of_ne (min'_le _ _ (mem_erase.mp h).2) (mem_erase.mp h).1.symm
    have nz : z ∉ l := fun h => (lt_irrefl z) (mem z (mem_union_left _ h))
    refine ⟨insert z l, r, by rw [card_insert_of_notMem nz, hl], ?_, ?_⟩
    · rw [insert_union, hr, insert_erase hz]
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx
    · exact mem _ (mem_union_right _ hy)
    exact ord _ hx _ hy

private lemma center (s : Finset ℕ) (hn : s.Nonempty) :
    ∃ m ∈ s, ∃ u : Finset ℕ, 0 ∈ u ∧ u.card = s.card ∧
      u.image (fun i => m+i) = s := by
  let m := s.min' hn
  let f := fun i : ℕ => i-m
  have hm : m ∈ s := min'_mem s hn
  have low : ∀ i ∈ s, m ≤ i := fun i hi => min'_le _ _ hi
  refine ⟨m, hm, s.image f, mem_image.mpr ⟨m,hm,Nat.sub_self m⟩, ?_, ?_⟩
  · apply card_image_of_injOn
    intro i hi j hj eq
    have := low i hi
    have := low j hj
    dsimp [f] at eq
    omega
  ext i
  constructor
  · intro h
    obtain ⟨_,hu,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    simpa [f,Nat.add_sub_of_le (low j hj)] using hj
  · intro hi
    exact mem_image.mpr ⟨f i,mem_image_of_mem _ hi,Nat.add_sub_of_le (low i hi)⟩

private lemma unpack {s : Finset ℕ} (m : ℕ)
    (h : hasDistinctMeans (s.image (fun i => m+i))) : hasDistinctMeans s := by
  let f := fun i : ℕ => m+i
  have inj : Function.Injective f := fun _ _ => Nat.add_left_cancel
  intro u v hu hv hu0 hv0 eq
  have he : u.image f = v.image f := by
    refine h _ _ (image_mono f hu) (image_mono f hv) (hu0.image f) (hv0.image f) ?_
    change (∑ i ∈ u.image f, i) * (v.image f).card = (∑ i ∈ v.image f, i) * (u.image f).card
    rw [card_image_of_injective _ inj, card_image_of_injective _ inj, sum_image inj.injOn,
        sum_image inj.injOn]
    change (∑ i ∈ u, (m+i)) * v.card = (∑ i ∈ v, (m+i)) * u.card
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,add_mul,eq]
    ring
  exact (image_injective inj) he

private lemma denseSide (s : Finset ℕ) (cap : ℕ) (n : 9 ≤ s.card)
    (good : hasDistinctMeans s) (bounds : ∀ i ∈ s, 0 < i ∧ i ≤ cap+1) :
    ∃ u : Finset ℕ, u.card = s.card ∧ hasDistinctMeans u ∧
      (∀ i ∈ u, 0 < i ∧ i ≤ cap+1) ∧ 5 ≤ (u.filter fun i => i ≤ cap/2+1).card := by
  by_cases h : 5 ≤ (s.filter fun i => i ≤ cap/2+1).card
  · exact ⟨s,rfl,good,bounds,h⟩
  let f := fun i : ℕ => cap+2-i
  obtain ⟨hc,_,hg⟩ := flip s (cap+2) (fun i hi => by have := bounds i hi; omega)
  refine ⟨s.image f,hc,hg good,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := bounds j hj
    dsimp [f]
    omega
  let r := s.filter (fun i => ¬ i ≤ cap/2+1)
  have hr : 5 ≤ r.card := by
    have := card_filter_add_card_filter_not (s := s) (fun i => i ≤ cap/2+1)
    unfold r
    omega
  have inj : Set.InjOn f ↑r := by
    intro i hi j hj eq
    have := bounds i (mem_filter.mp hi).1
    have := bounds j (mem_filter.mp hj).1
    dsimp [f] at eq
    omega
  rw [← card_image_of_injOn inj] at hr
  apply hr.trans (card_le_card ?_)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hjs,hj'⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_image_of_mem _ hjs,by dsimp [f]; omega⟩

private lemma blocks (s : Finset ℕ) (cap k : ℕ) (hk : 4 ≤ k)
    (n : s.card = 5+k) (good : hasDistinctMeans s)
    (bounds : ∀ i ∈ s, 0 < i ∧ i ≤ cap+1) :
    ∃ (p q : Finset ℕ) (t : ℕ),
      p ∈ (range (cap/2+1)).powersetCard 5 ∧ 0 ∈ p ∧
      q ∈ (range (cap-30)).powersetCard k ∧ 0 ∈ q ∧
      31 ≤ t ∧ (∀ x ∈ p, x < t) ∧ (∀ y ∈ q, t+y ≤ cap) ∧
      hasDistinctMeans (p ∪ q.image (fun i => t+i)) := by
  obtain ⟨u,cu,gu,bu,hf⟩ := denseSide s cap (by omega) good bounds
  obtain ⟨l,r,cl,eq,ord⟩ := initial u 5 (by omega)
  have dis : Disjoint l r := disjoint_left.mpr fun x hx hy => lt_irrefl _ (ord x hx x hy)
  have cr : r.card = k := by
    have := card_union_of_disjoint dis
    rw [eq] at this
    omega
  have bl (i : ℕ) (hi : i ∈ l) := bu i (eq ▸ mem_union_left r hi)
  have br (i : ℕ) (hi : i ∈ r) := bu i (eq ▸ mem_union_right l hi)
  have short (i : ℕ) (hi : i ∈ l) : i ≤ cap/2+1 := by
    by_contra! h
    have hs : (u.filter fun j => j ≤ cap/2+1) ⊆ l.erase i := by
      intro j hj
      obtain ⟨hu,hj'⟩ := mem_filter.mp hj
      rw [← eq] at hu
      exact mem_erase.mpr ⟨by omega,(mem_union.mp hu).resolve_right (fun hr => by
        have := ord i hi j hr
        omega)⟩
    have := card_le_card hs
    rw [card_erase_of_mem hi] at this
    omega
  obtain ⟨m,hm,p,hp,cp,lp⟩ := center l (card_pos.mp (by omega))
  obtain ⟨v,hv,q,hq,cq,rq⟩ := center r (card_pos.mp (by omega))
  let t := v-m
  have mv := ord m hm v hv
  have bm := bl m hm
  have vt : m+t = v := by unfold t; omega
  have pm (x : ℕ) (hx : x ∈ p) : m+x ∈ l := lp ▸ mem_image_of_mem _ hx
  have qv (y : ℕ) (hy : y ∈ q) : v+y ∈ r := rq ▸ mem_image_of_mem _ hy
  have low (x : ℕ) (hx : x ∈ p) : x < t := by
    have := ord _ (pm x hx) _ hv
    omega
  have high (y : ℕ) (hy : y ∈ q) : t+y ≤ cap := by
    have := br _ (qv y hy)
    omega
  have full : hasDistinctMeans (p ∪ q.image (fun i => t+i)) := by
    apply unpack m
    rw [image_union, lp, image_image]
    change hasDistinctMeans (l ∪ q.image (fun i => m+(t+i)))
    have feq : (fun i => m+(t+i)) = (fun i => v+i) := by funext i; omega
    rw [feq,rq,eq]
    exact gu
  have width : 31 ≤ t := by
    have gs : hasDistinctMeans (insert t p) := by
      apply heritable full
      apply insert_subset _ subset_union_left
      exact mem_union_right _ (mem_image.mpr ⟨0,hq,Nat.add_zero _⟩)
    have nt : t ∉ p := fun h => lt_irrefl _ (low t h)
    obtain ⟨i,_,j,hj,h⟩ := spread _ gs (insert_nonempty _ _)
    rw [card_insert_of_notMem nt, cp, cl] at h
    change a 6 ≤ _ at h
    rw [SixGapCertificate.a_six] at h
    rcases mem_insert.mp hj with rfl | hl
    · omega
    · have := low _ hl
      omega
  refine ⟨p,q,t,mem_powersetCard.mpr ⟨?_,cp.trans cl⟩,hp,
    mem_powersetCard.mpr ⟨?_,cq.trans cr⟩,hq,width,low,high,full⟩
  · intro x hx
    have := short _ (pm x hx)
    exact mem_range.mpr (by omega)
  · intro y hy
    have := high y hy
    exact mem_range.mpr (by omega)

-- The low and high summands can be recovered uniquely from their union.
private lemma recover {p : Finset ℕ} {t : ℕ} (lo : ∀ x ∈ p, x < t)
    {A B C E : Finset ℕ} (ha : A ⊆ p) (hc : C ⊆ p)
    (eq : A ∪ B.image (fun i => t+i) = C ∪ E.image (fun i => t+i)) :
    A ⊆ C ∧ B ⊆ E := by
  constructor
  · intro x hx
    have hu := mem_union_left (B.image (fun i => t+i)) hx
    rw [eq] at hu
    refine (mem_union.mp hu).resolve_right ?_
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have := lo _ (ha hx)
    omega
  · intro x hx
    have hu : t+x ∈ A ∪ B.image (fun i => t+i) :=
      mem_union_right _ (mem_image_of_mem (fun i => t+i) hx)
    rw [eq] at hu
    have hh := (mem_union.mp hu).resolve_left (fun h => by have := lo _ (hc h); omega)
    obtain ⟨i,hi,he⟩ := mem_image.mp hh
    have ix : i = x := Nat.add_left_cancel he
    exact ix ▸ hi

private lemma stats {p : Finset ℕ} {t : ℕ} (lo : ∀ x ∈ p, x < t)
    {A B : Finset ℕ} (ha : A ⊆ p) :
    let u := A ∪ B.image (fun i => t+i)
    u.card = A.card+B.card ∧
    (∑ i ∈ u, i) = (∑ i ∈ A, i) + (∑ i ∈ B, i) + t*B.card := by
  have inj : Function.Injective (fun i : ℕ => t+i) := fun _ _ => Nat.add_left_cancel
  have dis : Disjoint A (B.image (fun i => t+i)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have := lo _ (ha hx)
    omega
  dsimp only
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,sum_union dis,sum_image inj.injOn]
  refine ⟨rfl, ?_⟩
  change (∑ i ∈ A, i) + (∑ i ∈ B, (t+i)) = _
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  ring

private lemma crossing {p q : Finset ℕ} {t : ℕ} (lo : ∀ x ∈ p, x < t)
    (good : hasDistinctMeans (p ∪ q.image (fun i => t+i)))
    {A B C E : Finset ℕ} (ha : A ⊆ p) (hb : B ⊆ q) (hc : C ⊆ p) (he : E ⊆ q)
    (hu : 0 < A.card+B.card) (hv : 0 < C.card+E.card)
    (eq : ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) + t*(B.card*(C.card+E.card)) =
      ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) + t*(E.card*(A.card+B.card))) :
    A = C ∧ B = E := by
  let f := fun i : ℕ => t+i
  obtain ⟨cu,su⟩ := stats (B := B) lo ha
  obtain ⟨cv,sv⟩ := stats (B := E) lo hc
  have h : A ∪ B.image f = C ∪ E.image f := by
    refine good _ _ (union_subset_union ha (image_mono f hb))
      (union_subset_union hc (image_mono f he)) (card_pos.mp (by rw [cu]; exact hu))
      (card_pos.mp (by rw [cv]; exact hv)) ?_
    dsimp only [f]
    rw [cu,cv,su,sv]
    simp only [add_mul _ (t * _) _, mul_assoc t]
    exact eq
  have h1 := recover lo ha hc h
  have h2 := recover lo hc ha h.symm
  exact ⟨Subset.antisymm h1.1 h2.1, Subset.antisymm h1.2 h2.2⟩

set_option maxHeartbeats 2000000 in
private theorem lower (k cap m w : ℕ) (hk : 4 ≤ k) (hm : 0 < m)
    (prev : w+1 ≤ a m)
    (cover : ∀ p ∈ (range (cap/2+1)).powersetCard 5, 0 ∈ p → hasDistinctMeans p →
    ∀ q ∈ (range (cap-30)).powersetCard k, 0 ∈ q → hasDistinctMeans q →
      (∀ A ⊆ p, ∀ B ⊆ q, ∀ C ⊆ p, ∀ E ⊆ q,
        0 < A.card+B.card → 0 < C.card+E.card →
        B.card*(C.card+E.card) = E.card*(A.card+B.card) →
        ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) =
          ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) → A = C ∧ B = E) →
      ∀ t : ℕ, 31 ≤ t → (∀ x ∈ p, x < t) → (∀ y ∈ q, t+y ≤ cap) →
        (∀ u ⊆ p ∪ q.image (fun i => t+i), u.card = m →
          ∃ l ∈ u, ∃ r ∈ u, w ≤ r-l) →
        ∃ A ⊆ p, ∃ B ⊆ q, ∃ C ⊆ p, ∃ E ⊆ q,
          E.card*(A.card+B.card) < B.card*(C.card+E.card) ∧
          ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) + t*(B.card*(C.card+E.card)) =
            ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) + t*(E.card*(A.card+B.card))) :
    cap+2 ≤ a (5+k) := by
  obtain ⟨s,cs,pos,gs⟩ := witnesses (5+k)
  unfold a
  refine le_csInf ⟨s.sup id,s,cs,fun i hi => ⟨pos i hi,le_sup (f := id) hi⟩,gs⟩ ?_
  rintro M ⟨S,cn,bn,gn⟩
  by_contra! h
  obtain ⟨p,q,t,cp,zp,cq,zq,ht,lo,hi,full⟩ :=
    blocks S cap k hk cn gn (fun i h => ⟨(bn i h).1,by have := (bn i h).2; omega⟩)
  have gp : hasDistinctMeans p := heritable full subset_union_left
  have gq : hasDistinctMeans q := unpack t (heritable full subset_union_right)
  have compatible := cover p cp zp gp q cq zq gq
  have tests : ∀ t : ℕ, 31 ≤ t → (∀ x ∈ p, x < t) → (∀ y ∈ q, t+y ≤ cap) →
      (∀ u ⊆ p ∪ q.image (fun i => t+i), u.card = m →
        ∃ l ∈ u, ∃ r ∈ u, w ≤ r-l) →
      ∃ A ⊆ p, ∃ B ⊆ q, ∃ C ⊆ p, ∃ E ⊆ q,
        E.card*(A.card+B.card) < B.card*(C.card+E.card) ∧
        ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) + t*(B.card*(C.card+E.card)) =
          ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) + t*(E.card*(A.card+B.card)) := by
    apply compatible
    intro A ha B hb C hc E he hu hv slope base
    apply crossing lo full ha hb hc he hu hv
    rw [slope,base]
  have wide (u : Finset ℕ) (sub : u ⊆ p ∪ q.image (fun i => t+i)) (size : u.card = m) :
      ∃ l ∈ u, ∃ r ∈ u, w ≤ r-l := by
    obtain ⟨l,hl,r,hr,hh⟩ :=
      spread u (heritable full sub) (card_pos.mp (by omega))
    rw [size] at hh
    exact ⟨l,hl,r,hr,by omega⟩
  obtain ⟨A,ha,B,hb,C,hc,E,he,lt,eq⟩ := tests t ht lo hi wide
  have positive : 0 < B.card*(C.card+E.card) := lt_of_le_of_lt (Nat.zero_le _) lt
  have hB : 0 < B.card := Nat.pos_of_ne_zero (fun h => by simp [h] at positive)
  have hCE : 0 < C.card+E.card := Nat.pos_of_ne_zero (fun h => by simp [h] at positive)
  obtain ⟨rfl,rfl⟩ := crossing lo full ha hb hc he (by omega) hCE eq
  exact lt_irrefl _ lt

/-- Cover offsets for five points followed by four, using the six-point span bound. -/
def H1 : Prop :=
  ∀ p ∈ (range (254/2+1)).powersetCard 5, 0 ∈ p → hasDistinctMeans p →
    ∀ q ∈ (range (254-30)).powersetCard 4, 0 ∈ q → hasDistinctMeans q →
      (∀ A ⊆ p, ∀ B ⊆ q, ∀ C ⊆ p, ∀ E ⊆ q,
        0 < A.card+B.card → 0 < C.card+E.card →
        B.card*(C.card+E.card) = E.card*(A.card+B.card) →
        ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) =
          ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) → A = C ∧ B = E) →
      ∀ t : ℕ, 31 ≤ t → (∀ x ∈ p, x < t) → (∀ y ∈ q, t+y ≤ 254) →
        (∀ u ⊆ p ∪ q.image (fun i => t+i), u.card = 6 →
          ∃ l ∈ u, ∃ r ∈ u, 31 ≤ r-l) →
        ∃ A ⊆ p, ∃ B ⊆ q, ∃ C ⊆ p, ∃ E ⊆ q,
          E.card*(A.card+B.card) < B.card*(C.card+E.card) ∧
          ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) + t*(B.card*(C.card+E.card)) =
            ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) + t*(E.card*(A.card+B.card))

/-- Cover offsets for two blocks of five, using the nine-point span bound. -/
def H2 : Prop :=
  ∀ p ∈ (range (510/2+1)).powersetCard 5, 0 ∈ p → hasDistinctMeans p →
    ∀ q ∈ (range (510-30)).powersetCard 5, 0 ∈ q → hasDistinctMeans q →
      (∀ A ⊆ p, ∀ B ⊆ q, ∀ C ⊆ p, ∀ E ⊆ q,
        0 < A.card+B.card → 0 < C.card+E.card →
        B.card*(C.card+E.card) = E.card*(A.card+B.card) →
        ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) =
          ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) → A = C ∧ B = E) →
      ∀ t : ℕ, 31 ≤ t → (∀ x ∈ p, x < t) → (∀ y ∈ q, t+y ≤ 510) →
        (∀ u ⊆ p ∪ q.image (fun i => t+i), u.card = 9 →
          ∃ l ∈ u, ∃ r ∈ u, 255 ≤ r-l) →
        ∃ A ⊆ p, ∃ B ⊆ q, ∃ C ⊆ p, ∃ E ⊆ q,
          E.card*(A.card+B.card) < B.card*(C.card+E.card) ∧
          ((∑ i ∈ A, i)+(∑ i ∈ B, i)) * (C.card+E.card) + t*(B.card*(C.card+E.card)) =
            ((∑ i ∈ C, i)+(∑ i ∈ E, i)) * (A.card+B.card) + t*(E.card*(A.card+B.card))

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo hhi
  have nine : 256 ≤ a 9 :=
    lower 4 254 6 31 (by decide) (by decide)
      (by change 32 ≤ a 6; rw [SixGapCertificate.a_six]) h1
  rcases (show n = 9 ∨ n = 10 by omega) with rfl | rfl
  · exact nine
  · exact lower 5 510 9 255 (by decide) (by decide) nine h2

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H2_R1
