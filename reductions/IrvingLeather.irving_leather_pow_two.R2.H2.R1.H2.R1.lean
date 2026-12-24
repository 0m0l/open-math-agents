import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1

-- Reduction IrvingLeather.irving_leather_pow_two.R2.H2.R1.H2.R1 of step IrvingLeather.irving_leather_pow_two.R2.H2.R1.H2
-- Credit: @IvanTrendafilov

/-!
# Permutation histories for the Irving–Leather problem

Instead of seeking preference orders on a family, count the ideals of a
finite sequence of permutations. A step is supported by the rows whose
partners change. To select a step, one must also select every earlier
step meeting its support. A row is never allowed to return to a partner.

This uses the history viewpoint of Tohid Atashbar, The Cost of a Missing
Stable Pair (2026), Section 3, and the normalization of Ghorbani and
Mnich (arXiv:2611.06494). Here the construction uses just the given
subfamily of stable matchings. The history starts at the identity and
has exactly the original partner sets. A maximal refinement changes
exactly one cycle per step. The two remaining cases concern complete
and incomplete support. Each has a quadratic bound on the number of
steps and a prefix test eliminating histories with too few ideals.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1_H2_R1

open StableMarriage IrvingLeather Finset
open scoped Classical
variable {n q : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e936894f04645cb6ba1bbc4488e87550aa92df5a/reductions/IrvingLeather.irving_leather_pow_two.R2.lean#L17-L59 (via LTS Wiki)
private theorem opposite (p : Profile n) {a b : Matching n}
    (ha : IsStable p a) (hb : IsStable p b) (m : Fin n) :
    p.manRank m (a m) < p.manRank m (b m) ↔
      p.womanRank (b m) m < p.womanRank (b m) (a.symm (b m)) := by
  classical
  let S := Finset.univ.filter (fun i => p.manRank i (a i) < p.manRank i (b i))
  let T := Finset.univ.filter (fun w => p.womanRank w (b.symm w) < p.womanRank w (a.symm w))
  have hST : S.image a ⊆ T := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have h : p.manRank i (a i) < p.manRank i (b i) := (Finset.mem_filter.mp hi).2
    have hn : b i ≠ a i := fun e => (ne_of_lt h) (congrArg (p.manRank i) e.symm)
    have hne : i ≠ b.symm (a i) := by
      intro e
      exact hn (by simpa using congrArg b e)
    have hle := not_lt.mp (fun hl => hb i (a i) ⟨hn, h, hl⟩)
    have hlt := lt_of_le_of_ne hle (fun e => hne ((p.womanRank (a i)).injective e.symm))
    simpa [T] using hlt
  have hTS : T.image b.symm ⊆ S := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    have h : p.womanRank w (b.symm w) < p.womanRank w (a.symm w) := (Finset.mem_filter.mp hw).2
    have hn : a (b.symm w) ≠ w := by
      intro e
      have he : b.symm w = a.symm w := by simpa using congrArg a.symm e
      exact (ne_of_lt h) (congrArg (p.womanRank w) he)
    have hle := not_lt.mp (fun hl => ha (b.symm w) w ⟨hn, hl, h⟩)
    have hlt := lt_of_le_of_ne hle (fun e => hn ((p.manRank (b.symm w)).injective e))
    simpa [S] using hlt
  have hc := Finset.card_le_card hST
  rw [Finset.card_image_of_injective _ a.injective] at hc
  have he : T.image b.symm = S := Finset.eq_of_subset_of_card_le hTS
    ((Finset.card_image_of_injective _ b.symm.injective).symm ▸ hc)
  have hm : m ∈ S ↔ b m ∈ T := by
    rw [← he]
    constructor
    · intro h
      obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp h
      have hw' : w = b m := by simpa using congrArg b hew
      simpa only [hw'] using hw
    · intro h
      exact Finset.mem_image.mpr ⟨b m, h, b.symm_apply_apply _⟩
  simpa [S, T] using hm


/-- Enumerate distinct sets in a linear extension of reverse inclusion. -/
private theorem arrange {α : Type} (T : Finset (Finset α)) :
    ∃ (q : ℕ) (E : Fin q → Finset α),
      (∀ j, E j ∈ T) ∧ (∀ X ∈ T, ∃ j, E j = X) ∧
        ∀ i j, E j ⊆ E i → i ≤ j := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      exact ⟨0,Fin.elim0,fun j => Fin.elim0 j,by simp,fun i => Fin.elim0 i⟩
    obtain ⟨X,hx,high⟩ := T.exists_max_image Finset.card h
    obtain ⟨q,E,mem,onto,ord⟩ := ih (T.erase X) (erase_ssubset hx)
    let E' : Fin (q+1) → Finset α := Fin.cons X E
    have fst : E' 0 = X := rfl
    have rest (i : Fin q) : E' i.succ = E i := by simp [E']
    refine ⟨q+1,E',?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hx
      | succ j => rw [rest]; exact (mem_erase.mp (mem j)).2
    · intro Y hy
      by_cases eq : Y = X
      · exact ⟨0,fst.trans eq.symm⟩
      obtain ⟨j,hj⟩ := onto Y (mem_erase.mpr ⟨eq,hy⟩)
      exact ⟨j.succ,(rest _).trans hj⟩
    · intro i j
      cases i using Fin.cases with
      | zero => exact fun _ => Fin.zero_le _
      | succ i =>
        rw [rest]
        cases j using Fin.cases with
        | zero =>
          rw [fst]
          intro sub
          obtain ⟨ne,inside⟩ := mem_erase.mp (mem i)
          exact (ne (eq_of_subset_of_card_le sub (high _ inside)).symm).elim
        | succ j =>
          rw [rest]
          exact fun sub => Nat.succ_le_succ (show i.val ≤ j.val from ord _ _ sub)

/-- A monotone test on sets of matchings selects a permutation.
The best passing partner in a row is chosen. If two rows select the
same column then the one she ranks higher already has a strictly better
passing option. No closure assumption on the family is needed. -/
private theorem elect (p : Profile n) (s : Finset (Matching n))
    (hs : ∀ a ∈ s, IsStable p a)
    (diag : ∀ i j, i ≠ j → p.manRank i j < p.manRank i i)
    (avail : ∀ i, ∃ a ∈ s, a i = i)
    (F : Finset (Matching n) → Prop) (top : F s)
    (up : ∀ A B, A ⊆ B → F A → F B) :
    ∃ x : Matching n, ∀ i, (∃ a ∈ s, a i = x i) ∧
      F (s.filter fun a => p.manRank i (a i) ≤ p.manRank i (x i)) ∧
      ∀ w, (∃ a ∈ s, a i = w) →
        F (s.filter fun a => p.manRank i (a i) ≤ p.manRank i w) →
          p.manRank i (x i) ≤ p.manRank i w := by
  let R := p.manRank
  let W := p.womanRank
  let U (i : Fin n) := s.image (fun a => a i)
  let L (i w : Fin n) := s.filter (fun a => R i (a i) ≤ R i w)
  let P (i) := (U i).filter (fun w => F (L i w))
  have ok (i) : i ∈ P i := by
    refine mem_filter.mpr ⟨mem_image.mpr (avail i),up _ _ ?_ top⟩
    intro a ha
    refine mem_filter.mpr ⟨ha,?_⟩
    by_cases h : i = a i
    · exact le_of_eq (congrArg (R i) h.symm)
    exact (diag _ _ h).le
  choose x pass best using fun i => (P i).exists_min_image (R i) ⟨i,ok i⟩
  have observed (i) : x i ∈ U i := (mem_filter.mp (pass i)).1
  have cut (i) : F (L i (x i)) := (mem_filter.mp (pass i)).2
  have unique (i j : Fin n) (eq : x i = x j) :
      ¬W (x i) j < W (x i) i := by
    intro lt
    obtain ⟨c,hc,ec⟩ := mem_image.mp (observed i)
    obtain ⟨d,hd,ed⟩ := mem_image.mp (observed j)
    have earlier (a) (ha : a ∈ L i (x i)) : R j (a j) < R j (x j) := by
      obtain ⟨inside,le⟩ := mem_filter.mp ha
      have hw : W (x i) i ≤ W (x i) (a.symm (x i)) := by
        rcases lt_or_eq_of_le le with h|h
        · have e := opposite p (hs a inside) (hs c hc) i
          rw [ec] at e
          exact (e.mp h).le
        · have same := (R i).injective h
          rw [a.symm_apply_eq.mpr same.symm]
      have e := opposite p (hs a inside) (hs d hd) j
      rw [ed,← eq] at e
      rw [← eq]
      exact e.mpr (lt.trans_le hw)
    have seen : c ∈ L i (x i) := mem_filter.mpr ⟨hc,by rw [ec]⟩
    obtain ⟨e,he,maximal⟩ := (L i (x i)).exists_max_image (fun a => R j (a j)) ⟨c,seen⟩
    have mem : e j ∈ P j := by
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he).1,up _ _ ?_ (cut i)⟩
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,maximal _ ha⟩
    exact (earlier _ he).not_ge (best _ _ mem)
  have inj : Function.Injective x := by
    intro i j eq
    apply (W (x i)).injective
    refine le_antisymm (le_of_not_gt (unique i j eq)) ?_
    rw [eq]
    exact le_of_not_gt (unique j i eq.symm)
  let y := Equiv.ofBijective x ⟨inj,inj.surjective_of_finite (Equiv.refl _)⟩
  exact ⟨y,fun i => ⟨mem_image.mp (observed i),cut i,fun w hw h =>
    best i w (mem_filter.mpr ⟨mem_image.mpr hw,h⟩)⟩⟩

set_option maxHeartbeats 800000 in
/-- Turn on one new threshold set at each step. Every observed off-diagonal
pair is entered exactly at the step of its threshold. That same set
describes every row entering a new pair at this step. -/
theorem history (p : Profile n) (s : Finset (Matching n))
    (hs : ∀ a ∈ s, IsStable p a)
    (diag : ∀ i j, i ≠ j → p.manRank i j < p.manRank i i)
    (avail : ∀ i, ∃ a ∈ s, a i = i) :
    ∃ (q : ℕ) (x : Fin (q+1) → Matching n) (E : Fin q → Finset (Matching n)),
      (∀ i, x 0 i = i) ∧ (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) ∧
      (∀ i a b, a ≤ b → p.manRank i (x b i) ≤ p.manRank i (x a i)) ∧
      (∀ i w, (∃ a ∈ s, a i = w) ↔ ∃ t, x t i = w) ∧
      (∀ t : Fin q, ∀ i, x t.castSucc i ≠ x t.succ i →
        E t = s.filter (fun a => p.manRank i (a i) ≤ p.manRank i (x t.succ i))) ∧
      (∀ i w, i ≠ w → (∃ a ∈ s, a i = w) →
        ∃ j, E j = s.filter (fun a => p.manRank i (a i) ≤ p.manRank i w)) := by
  let R := p.manRank
  let L (i w : Fin n) := s.filter (fun a => R i (a i) ≤ R i w)
  let T := s.powerset.filter (fun A => ∃ i w, i ≠ w ∧ (∃ a ∈ s, a i = w) ∧ A = L i w)
  obtain ⟨q,E,mem,onto,ord⟩ := arrange T
  have event (i w) (ne : i ≠ w) (h : ∃ a ∈ s, a i = w) : ∃ j, E j = L i w :=
    onto _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),i,w,ne,h,rfl⟩)
  let F (t : Fin (q+1)) (A : Finset (Matching n)) :=
    s ⊆ A ∨ ∃ j : Fin q, j.val < t.val ∧ E j ⊆ A
  have top (t) : F t s := Or.inl (Subset.refl _)
  have up (t) (A B) (sub : A ⊆ B) (h : F t A) : F t B := by
    rcases h with h|⟨j,hj,h⟩
    · exact Or.inl (h.trans sub)
    exact Or.inr ⟨j,hj,h.trans sub⟩
  have later {t v} (h : t ≤ v) {A} (ha : F t A) : F v A := by
    rcases ha with a|⟨j,hj,a⟩
    · exact Or.inl a
    exact Or.inr ⟨j,hj.trans_le h,a⟩
  choose x X using fun t => elect p s hs diag avail (F t) (top t) (up t)
  have observed (t i) : ∃ a ∈ s, a i = x t i := (X t i).1
  have ok (t i) : F t (L i (x t i)) := (X t i).2.1
  have pick (t i w) (hw : ∃ a ∈ s, a i = w) (f : F t (L i w)) :
      R i (x t i) ≤ R i w := (X t i).2.2 _ hw f
  have mono (i a b) (le : a ≤ b) : R i (x b i) ≤ R i (x a i) :=
    pick b _ _ (observed a i) (later le (ok a i))
  have base (i) : x 0 i = i := by
    obtain ⟨a,ha,ea⟩ := avail i
    rcases ok 0 i with sub|⟨j,hj,_⟩
    · have h := (mem_filter.mp (sub ha)).2
      rw [ea] at h
      exact (by_contra fun ne => (diag _ _ (Ne.symm ne)).not_ge h)
    · exact (Nat.not_lt_zero _ hj).elim
  have ready (t : Fin (q+1)) (j : Fin q) (i w) (ne : i ≠ w) (e : E j = L i w) :
      F t (L i w) ↔ j.val < t.val := by
    constructor
    · rintro (sub|⟨k,hk,h⟩)
      · obtain ⟨a,ha,ea⟩ := avail i
        have h := (mem_filter.mp (sub ha)).2
        rw [ea] at h
        exact ((diag _ _ ne).not_ge h).elim
      · rw [← e] at h
        exact lt_of_le_of_lt (show j.val ≤ k.val from ord j k h) hk
    · intro lt
      exact Or.inr ⟨j,lt,e.subset⟩
  have enter (j : Fin q) (i w) (ne : i ≠ w) (seen : ∃ a ∈ s, a i = w)
      (e : E j = L i w) : x j.succ i = w ∧ x j.castSucc i ≠ w := by
    have le := pick j.succ i w seen ((ready _ _ _ _ ne e).mpr (Nat.lt_succ_self _))
    have absent : x j.castSucc i ≠ w := by
      intro eq
      have h := ok j.castSucc i
      rw [eq] at h
      exact (lt_irrefl _ ((ready _ _ _ _ ne e).mp h))
    refine ⟨?_,absent⟩
    apply (R i).injective
    refine le.antisymm (le_of_not_gt fun lt => ?_)
    have ne' : i ≠ x j.succ i := by
      intro eq
      rw [← eq] at lt
      exact lt.not_ge (diag _ _ ne).le
    obtain ⟨k,ek⟩ := event _ _ ne' (observed j.succ i)
    have sub : E k ⊆ E j := by
      rw [ek,e]
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans lt.le⟩
    have jk := ord j k sub
    have kj : k.val < j.val+1 := (ready _ _ _ _ ne' ek).mp (ok j.succ i)
    have eq : k = j := by omega
    subst k
    obtain ⟨a,ha,ea⟩ := seen
    have h : a ∈ E j := e.symm ▸ (show a ∈ L i w from mem_filter.mpr ⟨ha,by rw [ea]⟩)
    rw [ek] at h
    exact lt.not_ge (by simpa only [ea] using (mem_filter.mp h).2)
  refine ⟨q,x,E,base,?_,mono,?_,?_,event⟩
  · intro j
    obtain ⟨i,w,ne,seen,e⟩ := (mem_filter.mp (mem j)).2
    obtain ⟨he,hne⟩ := enter j i w ne seen e
    exact ⟨i,he.symm ▸ hne⟩
  · intro i w
    constructor
    · intro h
      by_cases eq : i = w
      · exact ⟨0,(base i).trans eq⟩
      obtain ⟨j,e⟩ := event _ _ eq h
      exact ⟨j.succ,(enter _ _ _ eq h e).1⟩
    · rintro ⟨t,rfl⟩
      exact observed _ _
  · intro j i changed
    have lt : R i (x j.succ i) < R i (x j.castSucc i) :=
      lt_of_le_of_ne (mono _ _ _ j.castSucc_le_succ)
        (fun h => changed ((R i).injective h).symm)
    have ne : i ≠ x j.succ i := by
      intro hi
      have low := mono i 0 j.castSucc (Fin.zero_le _)
      rw [base] at low
      rw [← hi] at lt
      exact lt.not_ge low
    obtain ⟨k,ek⟩ := event _ _ ne (observed j.succ i)
    have early : k.val < j.val+1 := (ready _ _ _ _ ne ek).mp (ok j.succ i)
    have late : ¬ k.val < j.val := fun h =>
      lt.not_ge (pick j.castSucc _ _ (observed j.succ i) ((ready _ _ _ _ ne ek).mpr h))
    exact (show k = j by omega) ▸ ek

/-- A stable matching is recovered from the thresholds it meets. In any one row
the steps making a change are selected in order, giving the ideal condition. -/
theorem encode (p : Profile n) (s : Finset (Matching n))
    (x : Fin (q+1) → Matching n) (E : Fin q → Finset (Matching n))
    (diag : ∀ i j, i ≠ j → p.manRank i j < p.manRank i i)
    (mono : ∀ i a b, a ≤ b → p.manRank i (x b i) ≤ p.manRank i (x a i))
    (cross : ∀ t : Fin q, ∀ i, x t.castSucc i ≠ x t.succ i →
      E t = s.filter (fun a => p.manRank i (a i) ≤ p.manRank i (x t.succ i)))
    (event : ∀ i w, i ≠ w → (∃ a ∈ s, a i = w) →
      ∃ j, E j = s.filter (fun a => p.manRank i (a i) ≤ p.manRank i w)) :
    s.card ≤ ((univ : Finset (Fin q)).powerset.filter fun A =>
      ∀ t u : Fin q, t < u → u ∈ A →
        (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card := by
  let code (a : Matching n) := univ.filter (fun j => a ∈ E j)
  have compare (a b : Matching n) (ha : a ∈ s) (h : code a = code b) (i) :
      p.manRank i (b i) ≤ p.manRank i (a i) := by
    by_cases ne : i = a i
    · rw [← ne]
      by_cases nb : i = b i
      · rw [← nb]
      exact (diag _ _ nb).le
    obtain ⟨j,hj⟩ := event i (a i) ne ⟨a,ha,rfl⟩
    have mem : j ∈ code a := mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact mem_filter.mpr ⟨ha,le_rfl⟩⟩
    rw [h] at mem
    have hb := (mem_filter.mp mem).2
    rw [hj] at hb
    exact (mem_filter.mp hb).2
  apply card_le_card_of_injOn code
  · intro a ha
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    rintro t u lt hu ⟨i,ct,cu⟩
    have h := (mem_filter.mp hu).2
    rw [cross u i cu] at h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [cross t i ct]
    exact mem_filter.mpr ⟨ha,(mem_filter.mp h).2.trans (mono i t.succ u.succ (Nat.succ_le_succ (show t.val ≤ u.val from lt.le)))⟩
  · intro a ha b hb eq
    exact Equiv.ext fun i => (p.manRank i).injective
      ((compare b a hb eq.symm i).antisymm (compare a b ha eq i))

/-- Every step permutes at least two rows. Each row moves to distinct new partners.
Thus the search only has to consider histories of quadratic length. -/
theorem short (x : Fin (q+1) → Matching n)
    (active : ∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i)
    (convex : ∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i) :
    2*q ≤ n*(n-1) := by
  let M (t : Fin q) (i : Fin n) : Prop := x t.castSucc i ≠ x t.succ i
  have two (t : Fin q) : 2 ≤ (univ.filter (M t)).card := by
    obtain ⟨i,hi⟩ := active t
    let j := (x t.castSucc).symm (x t.succ i)
    have eq : x t.castSucc j = x t.succ i := Equiv.apply_symm_apply _ _
    have ne : i ≠ j := fun h => hi ((congrArg (x t.castSucc) h).trans eq)
    have hj : M t j := fun e => ne ((x t.succ).injective (eq.symm.trans e))
    exact one_lt_card.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,ne⟩
  have few (i : Fin n) : (univ.filter (fun t => M t i)).card ≤ n-1 := by
    have sep (t u : Fin q) (lt : t < u) (hu : M u i) :
        x t.succ i ≠ x u.succ i := by
      intro eq
      have le : t.succ ≤ u.castSucc := Nat.succ_le_of_lt (show t.val < u.val from lt)
      exact hu ((convex i _ _ _ le u.castSucc_le_succ eq).trans eq)
    have eq : n-1 = (univ.erase (x 0 i)).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [eq]
    apply card_le_card_of_injOn (fun t : Fin q => x t.succ i)
    · intro t ht
      refine mem_erase.mpr ⟨fun h => ?_,mem_univ _⟩
      exact (mem_filter.mp ht).2
        ((convex i _ _ _ (Fin.zero_le _) t.castSucc_le_succ h.symm).trans h.symm)
    · intro t ht u hu e
      rcases lt_trichotomy t u with h|h|h
      · exact (sep _ _ h (mem_filter.mp hu).2 e).elim
      · exact h
      · exact (sep _ _ h (mem_filter.mp ht).2 e.symm).elim
  calc
    2*q = ∑ _t : Fin q, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ t : Fin q, (univ.filter (M t)).card := sum_le_sum fun t _ => two t
    _ = ∑ i : Fin n, (univ.filter (fun t => M t i)).card := by
      have boole {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
          (univ.filter p).card = ∑ a, if p a then (1:ℕ) else 0 := by
        simpa only [Nat.cast_id] using natCast_card_filter (R := ℕ) p univ
      simp only [boole]
      exact sum_comm
    _ ≤ ∑ _i : Fin n, (n-1) := sum_le_sum fun i _ => few i
    _ = n*(n-1) := by simp

/-- Assign each step to any one of its moving rows. Each valid set of steps
is encoded by one prefix length per row. This rules out histories cheaply,
before the ideal count is performed. -/
theorem prefix_bound (x : Fin (q+1) → Matching n)
    (f : Fin q → Fin n) (hf : ∀ t, x t.castSucc (f t) ≠ x t.succ (f t)) :
    ((univ : Finset (Fin q)).powerset.filter fun A =>
      ∀ t u : Fin q, t < u → u ∈ A →
        (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card
      ≤ ∏ i : Fin n, ((univ.filter fun t => f t = i).card + 1) := by
  let I := (univ : Finset (Fin q)).powerset.filter fun A =>
    ∀ t u : Fin q, t < u → u ∈ A →
      (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A
  let D (i) := univ.filter (fun t => f t = i)
  let code (A : Finset (Fin q)) (i : Fin n) : Fin ((D i).card + 1) :=
    ⟨(A ∩ D i).card, Nat.lt_succ_of_le (card_le_card inter_subset_right)⟩
  have sub (A B) (ha : A ∈ I) (hb : B ∈ I) (h : code A = code B) : A ⊆ B := by
    intro t ht
    by_contra ht'
    have rev : B ∩ D (f t) ⊆ A ∩ D (f t) := by
      intro u hu
      obtain ⟨hu,hd⟩ := mem_inter.mp hu
      have eq := (mem_filter.mp hd).2
      have change : x u.castSucc (f t) ≠ x u.succ (f t) := eq ▸ hf u
      refine mem_inter.mpr ⟨?_,hd⟩
      rcases lt_trichotomy t u with htu|htu|htu
      · exact (ht' ((mem_filter.mp hb).2 t u htu hu ⟨f t,hf t,change⟩)).elim
      · exact htu ▸ ht
      · exact (mem_filter.mp ha).2 u t htu ht ⟨f t,change,hf t⟩
    have e : (A ∩ D (f t)).card = (B ∩ D (f t)).card := congrArg Fin.val (congrFun h (f t))
    have same := eq_of_subset_of_card_le rev e.le
    have inA : t ∈ A ∩ D (f t) := mem_inter.mpr ⟨ht,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [← same] at inA
    exact ht' (mem_inter.mp inA).1
  have inj : Set.InjOn code I := fun A ha B hb h =>
    Subset.antisymm (sub _ _ ha hb h) (sub _ _ hb ha h.symm)
  have hc : I.card ≤ (univ : Finset ((i : Fin n) → Fin ((D i).card + 1))).card :=
    card_le_card_of_injOn code (fun _ _ => mem_univ _) inj
  simpa only [card_univ,Fintype.card_pi,Fintype.card_fin] using hc

set_option maxHeartbeats 650000 in
/-- Split one step at a permutation using only its two endpoint values in
each row. The original step label can be used for both halves. -/
private theorem subdivide (x : Fin (q+1) → Matching n)
    (active : ∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i)
    (t : Fin q) (z : Matching n)
    (mix : ∀ i, z i = x t.castSucc i ∨ z i = x t.succ i)
    (left : z ≠ x t.castSucc) (right : z ≠ x t.succ) :
    ∃ (y : Fin (q+2) → Matching n) (π : Fin (q+1) → Fin q),
      y 0 = x 0 ∧ Function.Surjective π ∧
      (∀ i w, (∃ j, x j i = w) ↔ ∃ j, y j i = w) ∧
      (∀ u : Fin (q+1), ∃ i, y u.castSucc i ≠ y u.succ i) ∧
      (∀ u : Fin (q+1), ∀ i, y u.castSucc i ≠ y u.succ i →
        y u.castSucc i = x (π u).castSucc i ∧ y u.succ i = x (π u).succ i) := by
  let y (a : Fin (q+2)) : Matching n :=
    if h : a.val ≤ t.val then x ⟨a.val,by omega⟩
    else if a.val = t.val+1 then z else x ⟨a.val-1,by omega⟩
  let π (a : Fin (q+1)) : Fin q :=
    if h : a.val ≤ t.val then ⟨a.val,by omega⟩ else ⟨a.val-1,by omega⟩
  have yl (a : Fin (q+1)) (h : a.val ≤ t.val) : y a.castSucc = x a := by
    simp [y,h]
  have yr (a : Fin (q+1)) (h : t.val < a.val) : y a.succ = x a := by
    simp [y,show ¬a.val+1 ≤ t.val by omega,ne_of_gt h]
  have ym : y t.castSucc.succ = z := by simp [y]
  have ylπ (a : Fin q) (h : a.val ≤ t.val) : π a.castSucc = a := by simp [π,h]
  have yrπ (a : Fin q) (h : t.val ≤ a.val) : π a.succ = a := by
    simp [π,show ¬a.val+1 ≤ t.val by omega]
  have decomp (u : Fin (q+1)) :
      (y u.castSucc = x (π u).castSucc ∧ y u.succ = x (π u).succ) ∨
      (π u = t ∧ y u.castSucc = x t.castSucc ∧ y u.succ = z) ∨
      (π u = t ∧ y u.castSucc = z ∧ y u.succ = x t.succ) := by
    by_cases h : u.val ≤ t.val
    · obtain ⟨v,rfl⟩ : ∃ v : Fin q, v.castSucc = u := ⟨⟨u.val,by omega⟩,rfl⟩
      change v.val ≤ t.val at h
      rw [ylπ v h,yl v.castSucc h]
      rcases lt_or_eq_of_le h with lt|eq
      · exact Or.inl ⟨rfl,yl v.succ lt⟩
      · obtain rfl := Fin.ext eq
        exact Or.inr (Or.inl ⟨rfl,rfl,ym⟩)
    · obtain ⟨v,rfl⟩ : ∃ v : Fin q, v.succ = u :=
        ⟨⟨u.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
      change ¬ v.val+1 ≤ t.val at h
      have le : t.val ≤ v.val := by omega
      rw [yrπ v le,yr v.succ (Nat.lt_succ_of_le le)]
      rcases lt_or_eq_of_le le with lt|eq
      · exact Or.inl ⟨yr v.castSucc lt,rfl⟩
      · obtain rfl := Fin.ext eq
        exact Or.inr (Or.inr ⟨rfl,ym,rfl⟩)
  refine ⟨y,π,yl 0 (Nat.zero_le _),?_,?_,?_,?_⟩
  · intro j
    rcases le_total j.val t.val with h|h
    · exact ⟨j.castSucc,ylπ j h⟩
    · exact ⟨j.succ,yrπ j h⟩
  · intro i w
    constructor
    · rintro ⟨j,rfl⟩
      rcases le_or_gt j.val t.val with h|h
      · exact ⟨j.castSucc,by rw [yl j h]⟩
      · exact ⟨j.succ,by rw [yr j h]⟩
    · rintro ⟨j,rfl⟩
      unfold y
      split
      · exact ⟨_,rfl⟩
      split
      · rcases mix i with h|h
        · exact ⟨_,h.symm⟩
        · exact ⟨_,h.symm⟩
      · exact ⟨_,rfl⟩
  · intro u
    by_contra! h
    have e : y u.castSucc = y u.succ := Equiv.ext h
    rcases decomp u with ⟨a,b⟩|⟨_,a,b⟩|⟨_,a,b⟩ <;> rw [a,b] at e
    · obtain ⟨i,hi⟩ := active (π u)
      exact hi (by rw [e])
    · exact left e.symm
    · exact right e
  · intro u i h
    rcases decomp u with ⟨a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩
    · rw [a,b]; exact ⟨rfl,rfl⟩
    · rw [a,b] at h
      rw [a,b,e]; exact ⟨rfl,(mix i).resolve_left (Ne.symm h)⟩
    · rw [a,b] at h
      rw [a,b,e]; exact ⟨(mix i).resolve_right h,rfl⟩

/-- A row of nonincreasing ranks visits each partner in an interval. -/
private theorem contiguous (p : Profile n) (x : Fin (q+1) → Matching n)
    (mono : ∀ i a b, a ≤ b → p.manRank i (x b i) ≤ p.manRank i (x a i)) :
    ∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i := by
  intro i a b c ab bc eq
  apply (p.manRank i).injective
  exact (mono _ _ _ ab).antisymm (by rw [eq]; exact mono _ _ _ bc)

set_option maxHeartbeats 850000 in
/-- Among histories satisfying the threshold description, take a longest
one. Consecutive permutations then differ by one cycle, expressed as
the absence of a third permutation using just their pairs. -/
theorem single_cycles (p : Profile n) (s : Finset (Matching n))
    (hs : ∀ a ∈ s, IsStable p a)
    (diag : ∀ i j, i ≠ j → p.manRank i j < p.manRank i i)
    (avail : ∀ i, ∃ a ∈ s, a i = i) :
    ∃ (q : ℕ) (x : Fin (q+1) → Matching n),
      2*q ≤ n*(n-1) ∧ (∀ i, x 0 i = i) ∧
      (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) ∧
      (∀ t : Fin q, ∀ z : Matching n, (∀ i, z i = x t.castSucc i ∨ z i = x t.succ i) →
        z = x t.castSucc ∨ z = x t.succ) ∧
      (∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i) ∧
      (∀ i w, (∃ a ∈ s, a i = w) ↔ ∃ t, x t i = w) ∧
      s.card ≤ ((univ : Finset (Fin q)).powerset.filter fun A =>
        ∀ t u : Fin q, t < u → u ∈ A →
          (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card := by
  let P (q : ℕ) := ∃ (x : Fin (q+1) → Matching n) (E : Fin q → Finset (Matching n)),
    (∀ i, x 0 i = i) ∧ (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) ∧
    (∀ i a b, a ≤ b → p.manRank i (x b i) ≤ p.manRank i (x a i)) ∧
    (∀ i w, (∃ a ∈ s, a i = w) ↔ ∃ t, x t i = w) ∧
    (∀ t : Fin q, ∀ i, x t.castSucc i ≠ x t.succ i →
      E t = s.filter (fun a => p.manRank i (a i) ≤ p.manRank i (x t.succ i))) ∧
    (∀ i w, i ≠ w → (∃ a ∈ s, a i = w) →
      ∃ j, E j = s.filter (fun a => p.manRank i (a i) ≤ p.manRank i w))
  let Q := (range (n*(n-1)+1)).filter P
  have inside (q) (h : P q) : q ∈ Q := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    obtain ⟨x,_,_,active,mono,_⟩ := h
    have := short x active (contiguous p x mono)
    omega
  obtain ⟨r,init⟩ := history p s hs diag avail
  obtain ⟨q,hq,maximal⟩ := Q.exists_max_image id ⟨r,inside r init⟩
  obtain ⟨x,E,base,active,mono,supp,cross,event⟩ := (mem_filter.mp hq).2
  have convex := contiguous p x mono
  refine ⟨q,x,short x active convex,base,active,?_,convex,supp,
    encode p s x E diag mono cross event⟩
  intro t z mix
  by_contra! h
  obtain ⟨y,π,first,onto,seen,moves,edges⟩ := subdivide x active t z mix h.1 h.2
  suffices more : P (q+1) from (Nat.not_succ_le_self q) (maximal _ (inside _ more))
  refine ⟨y,E ∘ π,fun i => by rw [first,base],moves,?_,
    fun i w => (supp i w).trans (seen i w),?_,?_⟩
  · intro i
    have dec : Antitone (fun a => p.manRank i (y a i)) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro u
      by_cases eq : y u.castSucc i = y u.succ i
      · exact le_of_eq (congrArg (p.manRank i) eq.symm)
      obtain ⟨l,r⟩ := edges u i eq
      rw [l,r]
      exact mono _ _ _ (π u).castSucc_le_succ
    exact fun _ _ hle => dec hle
  · intro u i h
    obtain ⟨l,r⟩ := edges u i h
    rw [r]
    exact cross _ _ (by rwa [← l,← r])
  · intro i w ne hw
    obtain ⟨t,ht⟩ := event i w ne hw
    obtain ⟨u,hu⟩ := onto t
    exact ⟨u,by rw [Function.comp_apply,hu,ht]⟩

/-- The complete case. Every row visits every column. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (q : ℕ) (x : Fin (q+1) → Matching (2^k)),
    2*q ≤ 2^k * (2^k-1) →
    (∀ i, x 0 i = i) →
    (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) →
    (∀ t : Fin q, ∀ z : Matching (2^k), (∀ i, z i = x t.castSucc i ∨ z i = x t.succ i) →
      z = x t.castSucc ∨ z = x t.succ) →
    (∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i) →
    (∀ f : Fin q → Fin (2^k), (∀ t, x t.castSucc (f t) ≠ x t.succ (f t)) →
      irvingLeatherCount k < ∏ i : Fin (2^k), ((univ.filter fun t => f t = i).card + 1)) →
    (∀ i w, ∃ t, x t i = w) →
    ((univ : Finset (Fin q)).powerset.filter fun A =>
      ∀ t u : Fin q, t < u → u ∈ A →
        (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card
      ≤ irvingLeatherCount k

/-- The incomplete case. Preserve the upper triangle, the minimum degree
product and the strict displacement threshold from the parent step. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (q : ℕ) (x : Fin (q+1) → Matching (2^k)),
    2*q ≤ 2^k * (2^k-1) →
    (∀ i, x 0 i = i) →
    (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) →
    (∀ t : Fin q, ∀ z : Matching (2^k), (∀ i, z i = x t.castSucc i ∨ z i = x t.succ i) →
      z = x t.castSucc ∨ z = x t.succ) →
    (∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i) →
    (∀ f : Fin q → Fin (2^k), (∀ t, x t.castSucc (f t) ≠ x t.succ (f t)) →
      irvingLeatherCount k < ∏ i : Fin (2^k), ((univ.filter fun t => f t = i).card + 1)) →
    (∃ i w, ∀ t, x t i ≠ w) →
    (∀ i w, i ≤ w → ∃ t, x t i = w) →
    (irvingLeatherCount k + 1)^2 ≤ ∏ i : Fin (2^k), (univ.image fun t => x t i).card →
    2^k + 2 * 2^(k-3) - 2 <
      (∑ i : Fin (2^k), univ.sup fun t => i.val - (x t i).val) →
    ((univ : Finset (Fin q)).powerset.filter fun A =>
      ∀ t u : Fin q, t < u → u ∈ A →
        (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card
      ≤ irvingLeatherCount k

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1.H2 := by
  intro full gap k hk s r card tri diag weight far
  by_contra! h
  obtain ⟨p,hp,hs⟩ :=
    OMA.R_IrvingLeather_irving_leather_pow_two_R2.realize_acyclic s r h
  subst r
  obtain ⟨q,x,len,base,active,one,convex,supp,enc⟩ :=
    single_cycles p s hs diag (fun i => tri i i le_rfl)
  have size := show irvingLeatherCount k < s.card by omega
  have large := size.trans_le enc
  have test (f : Fin q → Fin (2^k)) (hf : ∀ t, x t.castSucc (f t) ≠ x t.succ (f t)) :
      irvingLeatherCount k < ∏ i : Fin (2^k), ((univ.filter fun t => f t = i).card + 1) :=
    large.trans_le (prefix_bound x f hf)
  apply large.not_ge
  by_cases all : ∀ i w, ∃ t, x t i = w
  · exact full k hk q x len base active one convex test all
  push Not at all
  refine gap k hk q x len base active one convex test all
    (fun i w h => (supp i w).mp (tri i w h)) ?_ ?_
  · have eq (i) : univ.image (fun t => x t i) = s.image (fun a => a i) := by
      ext w
      simpa only [mem_image,mem_univ,true_and] using (supp i w).symm
    have unit := weight s (Subset.refl _) (fun _ => 1)
    simpa only [eq,card,prod_const_one,mul_one,sum_const,smul_eq_mul,Nat.cast_id] using unit
  · refine far.trans_le (sum_le_sum fun i _ => Finset.sup_le ?_)
    intro a ha
    obtain ⟨t,ht⟩ := (supp i (a i)).mp ⟨a,ha,rfl⟩
    rw [← ht]
    exact le_sup (f := fun t => i.val - (x t i).val) (mem_univ t)

end OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1_H2_R1
