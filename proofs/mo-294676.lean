import OMAStatements.S_mo_294676
import Mathlib

-- Problem: mo-294676
-- Upstream: https://mathoverflow.net/questions/294676
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Cardinal Ordinal
open scoped Cardinal Ordinal


namespace OMA.D294676

open OMA.S_mo_294676

/-- `x` and `y` first differ at `i`. -/
def Spl (x y : ℕ → Bool) (i : ℕ) : Prop := (∀ j < i, x j = y j) ∧ x i ≠ y i

/-- Conditions: a finite stem `f` of length `n`, and finitely many promises `(c, x)`. -/
structure Q where
  n : ℕ
  f : ℕ → ℕ
  F : Finset ((ℕ → ℕ) × (ℕ → Bool))
  hz : ∀ i, n ≤ i → f i = 0
  hb : ∀ i, f i ≤ i
  hr : ∀ a ∈ F, ∀ b ∈ F, a.1 = b.1 → ∀ i, Spl a.2 b.2 i → i < n ∧ f i ≠ a.1 i

theorem Q.ext' {p q : Q} (h1 : p.n = q.n) (h2 : p.f = q.f) (h3 : p.F = q.F) : p = q := by
  cases p; cases q; simp only at h1 h2 h3; subst h1 h2 h3; rfl

instance : PartialOrder Q where
  le q p := p.n ≤ q.n ∧ (∀ i < p.n, q.f i = p.f i) ∧ p.F ⊆ q.F
  le_refl p := ⟨le_rfl, fun _ _ => rfl, Finset.Subset.refl _⟩
  le_trans a b c h1 h2 := ⟨h2.1.trans h1.1,
    fun i hi => (h1.2.1 i (lt_of_lt_of_le hi h2.1)).trans (h2.2.1 i hi), h2.2.2.trans h1.2.2⟩
  le_antisymm a b h1 h2 := by
    have hn : a.n = b.n := le_antisymm h2.1 h1.1
    refine Q.ext' hn ?_ (Finset.Subset.antisymm h2.2.2 h1.2.2)
    funext i
    by_cases hi : i < b.n
    · exact h1.2.1 i hi
    · rw [a.hz i (by omega), b.hz i (by omega)]

theorem le_def (q p : Q) : q ≤ p ↔ p.n ≤ q.n ∧ (∀ i < p.n, q.f i = p.f i) ∧ p.F ⊆ q.F := Iff.rfl

/-- Conditions with support in `B`. -/
def St (B : Set (ℕ → ℕ)) : Set Q := {p | ∀ a ∈ p.F, a.1 ∈ B}

def Good (B : Set (ℕ → ℕ)) : Prop :=
  ∃ E : Set (ℕ → ℕ), E.Countable ∧ (∀ z ∈ E, ∀ i, z i ≤ i) ∧
    ∀ T : Finset (ℕ → ℕ), (↑T : Set (ℕ → ℕ)) ⊆ B → ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i ≤ i) →
      ∃ z ∈ E, (∀ i < n, z i = f i) ∧ ∀ᶠ m in Filter.atTop, ∀ c ∈ T, z m ≠ c m

theorem complete (B D : Set (ℕ → ℕ)) (h : B ⊆ D) : CompleteSubposet (St B) (St D) := by
  classical
  refine ⟨fun p hp a ha => h (hp a ha), ?_, ?_⟩
  · rintro p hp q hq ⟨r, hr, h1, h2⟩
    refine ⟨⟨r.n, r.f, r.F.filter (fun a => a.1 ∈ B), r.hz, r.hb, ?_⟩, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact r.hr a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
    · intro a ha
      exact (Finset.mem_filter.1 ha).2
    · exact ⟨h1.1, h1.2.1, fun a ha => Finset.mem_filter.2 ⟨h1.2.2 ha, hp a ha⟩⟩
    · exact ⟨h2.1, h2.2.1, fun a ha => Finset.mem_filter.2 ⟨h2.2.2 ha, hq a ha⟩⟩
  · intro A hA _ hmax p hp
    obtain ⟨q, hqA, r, hr, h1, h2⟩ := hmax
      ⟨p.n, p.f, p.F.filter (fun a => a.1 ∈ B), p.hz, p.hb, fun a ha b hb =>
        p.hr a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1⟩
      (fun a ha => (Finset.mem_filter.1 ha).2)
    obtain ⟨h11, h12, h13⟩ := h1
    simp only at h11 h12 h13
    have key : ∀ a ∈ r.F ∪ p.F, a.1 ∈ B → a ∈ r.F := by
      intro a ha hB
      rcases Finset.mem_union.1 ha with h' | h'
      · exact h'
      · exact h13 (Finset.mem_filter.2 ⟨h', hB⟩)
    have key2 : ∀ a ∈ r.F ∪ p.F, a.1 ∉ B → a ∈ p.F := by
      intro a ha hB
      rcases Finset.mem_union.1 ha with h' | h'
      · exact absurd (hr a h') hB
      · exact h'
    refine ⟨q, hqA, ⟨r.n, r.f, r.F ∪ p.F, r.hz, r.hb, ?_⟩, ?_, ?_, ?_⟩
    · intro a ha b hb hab i hi
      by_cases hB : a.1 ∈ B
      · exact r.hr a (key a ha hB) b (key b hb (hab ▸ hB)) hab i hi
      · obtain ⟨u, v⟩ := p.hr a (key2 a ha hB) b (key2 b hb (hab ▸ hB)) hab i hi
        refine ⟨lt_of_lt_of_le u h11, ?_⟩
        show r.f i ≠ _
        rw [h12 i u]; exact v
    · intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact h (hr a h')
      · exact hp a h'
    · exact ⟨h11, h12, Finset.subset_union_right⟩
    · exact ⟨h2.1, h2.2.1, h2.2.2.trans Finset.subset_union_left⟩

def res {α : Type} (l : ℕ) (c : ℕ → α) : List α := (List.range l).map c

theorem res_eq {α : Type} {l : ℕ} {c d : ℕ → α} : res l c = res l d ↔ ∀ i < l, c i = d i := by
  simp [res]

theorem exists_spl {x y : ℕ → Bool} (h : x ≠ y) : ∃ i, Spl x y i := by
  classical
  have h' : ∃ i, x i ≠ y i := Function.ne_iff.1 h
  exact ⟨Nat.find h', fun j hj => not_not.1 (Nat.find_min h' hj), Nat.find_spec h'⟩

theorem spl_unique {x y : ℕ → Bool} {i j : ℕ} (h : Spl x y i) (h' : Spl x y j) : i = j := by
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd (h'.1 i hl) h.2
  · exact hl
  · exact absurd (h.1 j hl) h'.2

theorem ev_spl (x y : ℕ → Bool) : ∀ᶠ N in Filter.atTop, ∀ i, Spl x y i → i < N := by
  by_cases h : x = y
  · subst h
    exact Filter.Eventually.of_forall fun N i hi => absurd rfl hi.2
  · obtain ⟨i, hi⟩ := exists_spl h
    filter_upwards [Filter.eventually_gt_atTop i] with N hN j hj
    rwa [spl_unique hj hi]

theorem ev_res (c d : ℕ → ℕ) : ∀ᶠ l in Filter.atTop, res l c = res l d → c = d := by
  by_cases h : c = d
  · exact Filter.Eventually.of_forall fun _ _ => h
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    filter_upwards [Filter.eventually_gt_atTop i] with N hN hh
    exact absurd (res_eq.1 hh i hN) hi

open Classical in
noncomputable def lab (l m : ℕ) (F : Finset ((ℕ → ℕ) × (ℕ → Bool))) :
    Finset (List ℕ × List Bool) := F.image (fun a => (res l a.1, res m a.2))

def Pc (E : Set (ℕ → ℕ)) (B : Set (ℕ → ℕ)) (j : E × ℕ × ℕ × Finset (List ℕ × List Bool)) :
    Set Q := {p | p ∈ St B ∧ (∀ i < p.n, j.1.1 i = p.f i) ∧
      (∀ i, j.2.1 ≤ i → ∀ a ∈ p.F, j.1.1 i ≠ a.1 i) ∧
      (∀ a ∈ p.F, ∀ b ∈ p.F, res j.2.2.1 a.1 = res j.2.2.1 b.1 → a.1 = b.1) ∧
      lab j.2.2.1 j.2.1 p.F = j.2.2.2}

theorem centered_of_good (B : Set (ℕ → ℕ)) (h : Good B) : SigmaCentered (St B) := by
  classical
  obtain ⟨E, hE, hb, hg⟩ := h
  haveI : Countable E := hE.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat (E × ℕ × ℕ × Finset (List ℕ × List Bool))
  refine ⟨fun n => {p | ∃ j, e j = n ∧ p ∈ Pc E B j}, ?_, ?_, ?_⟩
  · rintro n p ⟨j, _, hp⟩
    exact hp.1
  · intro p hp
    obtain ⟨z, hz, h1, h2⟩ := hg (p.F.image Prod.fst) (by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      exact hp a ha) p.n p.f p.hb
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 h2
    have h3 : ∀ᶠ l in Filter.atTop, ∀ a ∈ p.F, ∀ b ∈ p.F, res l a.1 = res l b.1 → a.1 = b.1 := by
      rw [Filter.eventually_all_finset]
      intro a _
      rw [Filter.eventually_all_finset]
      intro b _
      exact ev_res _ _
    obtain ⟨l, hl⟩ := h3.exists
    refine Set.mem_iUnion.2 ⟨e (⟨z, hz⟩, m, l, lab l m p.F), _, rfl, hp, h1, ?_, hl, rfl⟩
    intro i hi a ha
    exact hm i hi a.1 (Finset.mem_image_of_mem _ ha)
  · intro n G hG
    rcases G.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · exact ⟨⟨0, fun _ => 0, ∅, fun _ _ => rfl, fun _ => Nat.zero_le _, by simp⟩,
        by intro a ha; simp at ha, by simp⟩
    obtain ⟨⟨⟨z, hz⟩, m, l, R⟩, hj, -⟩ := hG (Finset.mem_coe.2 hp0)
    have hG' : ∀ p ∈ G, p ∈ Pc E B (⟨z, hz⟩, m, l, R) := by
      intro p hp
      obtain ⟨j', hj', hp'⟩ := hG (Finset.mem_coe.2 hp)
      rwa [he (hj'.trans hj.symm)] at hp'
    let F := G.biUnion Q.F
    have hN : ∀ᶠ N in Filter.atTop, (∀ a ∈ F, ∀ b ∈ F, ∀ i, Spl a.2 b.2 i → i < N) ∧
        ∀ p ∈ G, p.n ≤ N := by
      refine Filter.Eventually.and ?_ ?_
      · rw [Filter.eventually_all_finset]
        intro a _
        rw [Filter.eventually_all_finset]
        intro b _
        exact ev_spl _ _
      · rw [Filter.eventually_all_finset]
        intro p _
        exact Filter.eventually_ge_atTop _
    obtain ⟨N, hN1, hN2⟩ := hN.exists
    refine ⟨⟨N, fun i => if i < N then z i else 0, F, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      exact if_neg (by omega)
    · intro i
      split_ifs
      · exact hb z hz i
      · exact Nat.zero_le _
    · intro a ha b hb' hab i hi
      have hiN := hN1 a ha b hb' i hi
      refine ⟨hiN, ?_⟩
      rw [if_pos hiN]
      obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨p', hp', hbp⟩ := Finset.mem_biUnion.1 hb'
      obtain ⟨-, a1, a2, a3, a4⟩ := hG' p hp
      obtain ⟨-, -, -, -, b4⟩ := hG' p' hp'
      dsimp only at a1 a2 a3 a4 b4
      by_cases him : m ≤ i
      · exact a2 i him a hap
      · have : (res l b.1, res m b.2) ∈ lab l m p.F := by
          rw [a4, ← b4]
          exact Finset.mem_image_of_mem (fun a => (res l a.1, res m a.2)) hbp
        obtain ⟨d, hd, hde⟩ := Finset.mem_image.1 this
        have e1 : res l d.1 = res l b.1 := congrArg Prod.fst hde
        have e2 : res m d.2 = res m b.2 := congrArg Prod.snd hde
        have e3 : a.1 = d.1 := a3 a hap d hd (by rw [e1, hab])
        have e4 := res_eq.1 e2
        have hs : Spl a.2 d.2 i := by
          refine ⟨fun j hj => ?_, ?_⟩
          · rw [hi.1 j hj, e4 j (by omega)]
          · rw [e4 i (by omega)]; exact hi.2
        obtain ⟨u, v⟩ := p.hr a hap d hd e3 i hs
        rw [a1 i u]; exact v
    · intro a ha
      obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.1 ha
      exact (hG' p hp).1 a hap
    · intro p hp
      refine ⟨hN2 p hp, ?_, Finset.subset_biUnion_of_mem Q.F hp⟩
      intro i hi
      have := hN2 p hp
      show (if i < N then z i else 0) = _
      rw [if_pos (by omega)]
      exact (hG' p hp).2.1 i hi

theorem baire (K : ℕ → Set (ℕ → Bool)) (h : ∀ x, ∃ n, x ∈ K n) :
    ∃ n, (K n).Nonempty ∧ ∃ L, ∀ i, L ≤ i → ∃ x ∈ K n, ∃ y ∈ K n, Spl x y i := by
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (f := fun n => closure (K n))
    (fun n => isClosed_closure)
    (Set.eq_univ_of_forall fun x => by
      obtain ⟨n, hn⟩ := h x
      exact Set.mem_iUnion.2 ⟨n, subset_closure hn⟩)
  obtain ⟨s, ⟨x', L, rfl⟩, hxs, hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx
      isOpen_interior
  have hs' : PiNat.cylinder x' L ⊆ closure (K n) := hs.trans interior_subset
  have app : ∀ (w : ℕ → Bool) (i : ℕ), w ∈ PiNat.cylinder x' L →
      ∃ v ∈ K n, ∀ j < i, v j = w j := by
    intro w i hw
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 (hs' hw) (PiNat.cylinder w i)
      (PiNat.isOpen_cylinder _ w i) (PiNat.self_mem_cylinder w i)
    exact ⟨v, hv2, fun j hj => hv1 j hj⟩
  refine ⟨n, ?_, L, ?_⟩
  · obtain ⟨v, hv, _⟩ := app x' 0 (PiNat.self_mem_cylinder x' L)
    exact ⟨v, hv⟩
  · intro i hi
    have hc : ∀ b : Bool, Function.update x' i b ∈ PiNat.cylinder x' L := by
      intro b j hj
      exact Function.update_of_ne (by omega) _ _
    obtain ⟨v, hv, hv'⟩ := app _ (i + 1) (hc true)
    obtain ⟨w, hw, hw'⟩ := app _ (i + 1) (hc false)
    refine ⟨v, hv, w, hw, ?_, ?_⟩
    · intro j hj
      rw [hv' j (by omega), hw' j (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rw [hv' i (by omega), hw' i (by omega)]
      simp

theorem good_of_centered (B : Set (ℕ → ℕ)) (h : SigmaCentered (St B)) : Good B := by
  classical
  obtain ⟨C, hC, hcov, hcen⟩ := h
  have hy : ∀ n i, ∃ v ≤ i, ∀ G : Finset Q, (↑G : Set Q) ⊆ C n →
      ∃ q : Q, (∀ p ∈ G, q ≤ p) ∧ q.f i = v := by
    intro n i
    by_contra hcon
    have hcon' : ∀ v, ∃ G : Finset Q, v ≤ i → (↑G : Set Q) ⊆ C n ∧
        ∀ q : Q, (∀ p ∈ G, q ≤ p) → q.f i ≠ v := by
      intro v
      by_contra hv
      apply hcon
      refine ⟨v, ?_, ?_⟩
      · by_contra hvi
        exact hv ⟨∅, fun h => absurd h hvi⟩
      · intro G hG
        by_contra hq
        exact hv ⟨G, fun _ => ⟨hG, fun q hq1 hq2 => hq ⟨q, hq1, hq2⟩⟩⟩
    choose G hG using hcon'
    obtain ⟨q, _, hq⟩ := hcen n ((Finset.range (i + 1)).biUnion G) (by
      intro p hp
      obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hp)
      exact (hG v (by have := Finset.mem_range.1 hv; omega)).1 hpv)
    have hqi := q.hb i
    exact (hG (q.f i) hqi).2 q (fun p hp => hq p (Finset.mem_biUnion.2
      ⟨q.f i, Finset.mem_range.2 (by omega), hp⟩)) rfl
  choose y hy1 hy2 using hy
  refine ⟨Set.range y, Set.countable_range y, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ i
    exact hy1 n i
  intro T hT n f hf
  by_contra hcon
  let p : (ℕ → Bool) → Q := fun x =>
    ⟨n, fun i => if i < n then f i else 0, T.image (fun c => (c, x)),
      fun i hi => if_neg (by omega), fun i => by
        split_ifs
        · exact hf i
        · exact Nat.zero_le _, by
        intro a ha b hb _ i hi
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hb
        exact absurd rfl hi.2⟩
  have hp : ∀ x, p x ∈ St B := by
    intro x a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    exact hT hc
  obtain ⟨k, ⟨x0, hx0⟩, L, hL⟩ := baire (fun k => {x | p x ∈ C k})
    (fun x => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov (hp x))
      exact ⟨k, hk⟩)
  apply hcon
  refine ⟨y k, ⟨k, rfl⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨q, hq, hqi⟩ := hy2 k i {p x0} (by simpa using hx0)
    rw [← hqi, (hq (p x0) (by simp)).2.1 i hi]
    exact if_pos hi
  · filter_upwards [Filter.eventually_ge_atTop L] with i hi c hc
    obtain ⟨x, hx, x', hx', hs⟩ := hL i hi
    obtain ⟨q, hq, hqi⟩ := hy2 k i {p x, p x'} (by
      intro r hr
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr) with rfl | hr
      · exact hx
      · rw [Finset.mem_singleton.1 hr]; exact hx')
    rw [← hqi]
    exact (q.hr (c, x) ((hq (p x) (by simp)).2.2 (Finset.mem_image_of_mem _ hc))
      (c, x') ((hq (p x') (by simp)).2.2 (Finset.mem_image_of_mem _ hc)) rfl i hs).2

theorem not_good_univ : ¬ Good Set.univ := by
  rintro ⟨E, hE, _, hg⟩
  have hne : E.Nonempty := by
    obtain ⟨z, hz, _⟩ := hg ∅ (by simp) 0 (fun _ => 0) (fun _ => Nat.zero_le _)
    exact ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := hE.exists_eq_range hne
  obtain ⟨_, ⟨n, rfl⟩, _, h⟩ := hg {fun i => y (Nat.unpair i).1 i} (by simp) 0 (fun _ => 0)
    (fun _ => Nat.zero_le _)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 h
  exact hm (Nat.pair n m) (Nat.right_le_pair n m) _ (Finset.mem_singleton_self _) (by simp)

theorem good_finite (B : Set (ℕ → ℕ)) (hB : B.Finite) : Good B := by
  classical
  obtain ⟨T, rfl⟩ := hB.exists_finset_coe
  have hw : ∀ i, ∃ v ≤ i, T.card ≤ i → ∀ c ∈ T, v ≠ c i := by
    intro i
    by_cases hi : T.card ≤ i
    · obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := T.image (fun c => c i)) (t := Finset.range (i + 1)) (by
          rw [Finset.card_range]
          exact lt_of_le_of_lt Finset.card_image_le (by omega))
      refine ⟨v, by have := Finset.mem_range.1 hv; omega, fun _ c hc h => hv' ?_⟩
      exact Finset.mem_image.2 ⟨c, hc, h.symm⟩
    · exact ⟨0, Nat.zero_le _, fun h => absurd h hi⟩
  choose w hw1 hw2 using hw
  refine ⟨Set.range (fun (l : List ℕ) i => min i (l.getD i (w i))), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩ i
    exact min_le_left _ _
  · intro T' hT' n f hf
    refine ⟨_, ⟨res n f, rfl⟩, ?_, ?_⟩
    · intro i hi
      have := hf i
      simp [res, List.getD, hi, this]
    · filter_upwards [Filter.eventually_ge_atTop (max n T.card)] with i hi c hc
      have h1 : n ≤ i := (le_max_left _ _).trans hi
      have h2 := hw1 i
      have h3 := hw2 i ((le_max_right _ _).trans hi) c (hT' hc)
      have h4 : (res n f).getD i (w i) = w i := by
        apply List.getD_eq_default
        simpa [res] using h1
      rw [h4,min_eq_right h2]; exact h3

theorem exists_min : ∃ B : Set (ℕ → ℕ), ¬ Good B ∧ ∀ D : Set (ℕ → ℕ), #D < #B → Good D := by
  obtain ⟨B, hB, hm⟩ := (InvImage.wf (fun B : Set (ℕ → ℕ) => #B) Cardinal.lt_wf).has_min
    {B | ¬ Good B} ⟨_, not_good_univ⟩
  exact ⟨B, hB, fun D hD => by
    by_contra h
    exact hm D h hD⟩

end OMA.D294676

open OMA.S_mo_294676 OMA.D294676 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294676.main) := by
  classical
  intro hmain
  obtain ⟨B, hB, hmin⟩ := exists_min
  have hinf : ℵ₀ ≤ #B := by
    by_contra h
    exact hB (good_finite B (Cardinal.lt_aleph0_iff_set_finite.1 (not_le.1 h)))
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq B
  let ρ : B → Ordinal.{0} := fun b => Ordinal.typein r b
  have hρ : ∀ b, ρ b < (#B).ord := fun b => by rw [hr]; exact Ordinal.typein_lt_type r b
  let D : Ordinal.{0} → Set (ℕ → ℕ) := fun α => {c | ∃ h : c ∈ B, ρ ⟨c, h⟩ < α}
  have hD : ∀ α < (#B).ord, Good (D α) := by
    intro α hα
    rw [hr] at hα
    obtain ⟨b, rfl⟩ := Ordinal.typein_surj r hα
    apply hmin
    refine lt_of_le_of_lt ?_ (Cardinal.card_typein_lt b hr)
    have e : (Ordinal.typein r b).card = #{a : B // r a b} := rfl
    rw [e]
    refine Cardinal.mk_le_of_injective
      (f := fun c : D (Ordinal.typein r b) =>
        (⟨⟨c.1, c.2.1⟩, (Ordinal.typein_lt_typein r).1 c.2.2⟩ : {a : B // r a b})) ?_
    intro c d hcd
    exact Subtype.ext (congrArg (fun t => t.1.1) hcd)
  have hlim : Order.IsSuccLimit (#B).ord := Cardinal.isSuccLimit_ord hinf
  -- finite subsets are bounded
  have hbd : ∀ γ : Ordinal.{0}, Order.IsSuccLimit γ → ∀ T : Finset (ℕ → ℕ),
      (∀ c ∈ T, c ∈ D γ) → ∃ α < γ, ∀ c ∈ T, c ∈ D α := by
    intro γ hγ T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, hγ.bot_lt, by simp⟩
    | insert c T _ ih =>
      intro hT
      obtain ⟨α, hα, h1⟩ := ih fun d hd => hT d (Finset.mem_insert_of_mem hd)
      obtain ⟨hc, hc'⟩ := hT c (Finset.mem_insert_self _ _)
      refine ⟨max α (Order.succ (ρ ⟨c, hc⟩)), max_lt hα (hγ.succ_lt hc'), ?_⟩
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact ⟨hc, lt_of_lt_of_le (Order.lt_succ _) (le_max_right _ _)⟩
      · obtain ⟨u, v⟩ := h1 d hd
        exact ⟨u, lt_of_lt_of_le v (le_max_left _ _)⟩
  have hDB : ∀ c ∈ B, c ∈ D (#B).ord := fun c hc => ⟨hc, hρ _⟩
  have hcof : ℵ₀ < (#B).ord.cof := by
    by_contra hcon
    obtain ⟨ι, f, hf, hι⟩ := Ordinal.exists_lsub_cof (#B).ord
    haveI : Countable ι := Cardinal.mk_le_aleph0_iff.1 (hι ▸ not_lt.1 hcon)
    have hfl : ∀ i, f i < (#B).ord := fun i => hf ▸ Ordinal.lt_lsub f i
    choose E hE1 hE2 hE3 using fun i => hD (f i) (hfl i)
    apply hB
    refine ⟨⋃ i, E i, Set.countable_iUnion hE1, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      exact hE2 i z hi
    · intro T hT n g hg
      obtain ⟨α, hα, hTα⟩ := hbd _ hlim T fun c hc => hDB c (hT hc)
      obtain ⟨i, hi⟩ := Ordinal.lt_lsub_iff.1 (hf.symm ▸ hα : α < Ordinal.lsub f)
      obtain ⟨z, hz, h⟩ := hE3 i T (fun c hc => by
        obtain ⟨u, v⟩ := hTα c hc
        exact ⟨u, lt_of_lt_of_le v hi⟩) n g hg
      exact ⟨z, Set.mem_iUnion.2 ⟨i, hz⟩, h⟩
  have hc : (#B).ord < (Order.succ (Cardinal.continuum : Cardinal.{0})).ord := by
    rw [Cardinal.ord_lt_ord, Order.lt_succ_iff]
    refine (Cardinal.mk_set_le B).trans ?_
    simp
  have key := hmain.1 _ hlim hcof hc Q (fun α => St (D α.1))
    (fun α => centered_of_good _ (hD α.1 α.2))
    (fun α β hab => complete _ _ fun c hc => ⟨hc.1, hc.2.trans hab⟩)
    (by
      intro γ hγ
      apply Set.Subset.antisymm
      · intro p hp
        obtain ⟨α, hα, h⟩ := hbd γ.1 hγ (p.F.image Prod.fst) (by
          intro c hc
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
          exact hp a ha)
        refine Set.mem_iUnion.2 ⟨⟨⟨α, lt_trans hα γ.2⟩, hα⟩, ?_⟩
        intro a ha
        exact h a.1 (Finset.mem_image_of_mem _ ha)
      · intro p hp
        obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hp
        intro a ha
        obtain ⟨u, v⟩ := hα a ha
        exact ⟨u, lt_trans v α.2⟩)
  have hU : (⋃ α : Set.Iio (#B).ord, St (D α.1)) = St B := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hp
      intro a ha
      exact (hα a ha).1
    · intro p hp
      obtain ⟨α, hα, h⟩ := hbd _ hlim (p.F.image Prod.fst) (by
        intro c hc
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
        exact hDB _ (hp a ha))
      refine Set.mem_iUnion.2 ⟨⟨α, hα⟩, ?_⟩
      intro a ha
      exact h a.1 (Finset.mem_image_of_mem _ ha)
  rw [hU] at key
  exact hB (good_of_centered B key)
