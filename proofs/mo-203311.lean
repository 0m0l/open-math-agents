import OMAStatements.S_mo_203311

open OMA.S_mo_203311

namespace OMA.P_mo_203311

/-- A system of finite, pairwise disjoint arc sets in `A`, with a walk from `c i` to `y` in the
`i`-th set. -/
def FinSys {V I : Type*} (A : Set (V × V)) (c : I → V) (y : V) (R : I → Finset (V × V)) :
    Prop :=
  (∀ i, (↑(R i) : Set (V × V)) ⊆ A) ∧
    (∀ i, Relation.ReflTransGen (fun a b => (a, b) ∈ R i) (c i) y) ∧
    (∀ i j, i ≠ j → Disjoint (R i) (R j))

/-- A walk uses only finitely many arcs. -/
theorem walk_finset {V : Type*} {R : Set (V × V)} {a y : V}
    (h : Relation.ReflTransGen (fun p q => (p, q) ∈ R) a y) :
    ∃ F : Finset (V × V), (↑F : Set (V × V)) ⊆ R ∧
      Relation.ReflTransGen (fun p q => (p, q) ∈ F) a y := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨F, hF, hw⟩ := ih
    refine ⟨insert (b, c) F, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 he) with rfl | he'
      · exact hbc
      · exact hF (Finset.mem_coe.2 he')
    · have hw' : Relation.ReflTransGen (fun p q => (p, q) ∈ insert (b, c) F) a b :=
        Relation.ReflTransGen.mono (fun p q h => Finset.mem_insert_of_mem h) _ _ hw
      exact hw'.tail (Finset.mem_insert_self _ _)

theorem finite_system {V I : Type*} (A : Set (V × V)) (c : I → V) (y : V)
    (h : PathSystem A c y) : ∃ R : I → Finset (V × V), FinSys A c y R := by
  obtain ⟨R, hRA, hRw, hRd⟩ := h
  choose F hF hFw using fun i => walk_finset (hRw i)
  exact ⟨F, fun i => (hF i).trans (hRA i), hFw, fun i j hij =>
    Finset.disjoint_coe.1 (Disjoint.mono (hF i) (hF j) (hRd i j hij))⟩

/-- A walk from inside `W` to outside `W` uses an arc leaving `W`. -/
theorem leave {V : Type*} {F : Finset (V × V)} {W : Set V} {a y : V}
    (h : Relation.ReflTransGen (fun p q => (p, q) ∈ F) a y) (ha : a ∈ W) (hy : y ∉ W) :
    ∃ e ∈ F, e.1 ∈ W ∧ e.2 ∉ W := by
  induction h with
  | refl => exact absurd ha hy
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ W
    · exact ⟨(b, c), hbc, hb, hy⟩
    · exact ih hb

/-- The cut condition from one path system. -/
theorem cut_of_sys {V I : Type*} (A : Set (V × V)) (s c : I → V) (y : V)
    (R : I → Finset (V × V)) (hR : FinSys A c y R) (E : Finset (V × V)) (W : Set V)
    (hy : y ∉ W) (hsub : ∀ i, R i ⊆ E) (hcW : ∀ i, s i ∈ W → c i ∈ W) (x0 : V) :
    ∃ g : I → V × V, (∀ i, s i ∈ W → g i ∈ E ∧ (g i).1 ∈ W ∧ (g i).2 ∉ W) ∧
      (∀ i j, s i ∈ W → s j ∈ W → g i = g j → i = j) := by
  classical
  have hex : ∀ i, ∃ e : V × V, s i ∈ W → e ∈ R i ∧ e.1 ∈ W ∧ e.2 ∉ W := by
    intro i
    by_cases h : s i ∈ W
    · obtain ⟨e, he, h1, h2⟩ := leave (hR.2.1 i) (hcW i h) hy
      exact ⟨e, fun _ => ⟨he, h1, h2⟩⟩
    · exact ⟨(x0, x0), fun h' => absurd h' h⟩
  choose g hg using hex
  refine ⟨g, fun i hi => ⟨hsub i (hg i hi).1, (hg i hi).2⟩, fun i j hi hj hij => ?_⟩
  by_contra hne
  have hj' := (hg j hj).1
  rw [← hij] at hj'
  exact Finset.disjoint_left.1 (hR.2.2 i j hne) (hg i hi).1 hj'

/-- A vertex with finitely many predecessors. -/
theorem finite_preds {V : Type*} (A : Set (V × V))
    (hback : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, (f (n + 1), f n) ∈ A)
    (F : Finset V) (y0 : V) (hy0 : y0 ∉ F) :
    ∃ y ∉ F, {z | (z, y) ∈ A}.Finite := by
  classical
  by_contra hcon
  have hinf : ∀ y ∉ F, {z | (z, y) ∈ A}.Infinite := fun y hy h => hcon ⟨y, hy, h⟩
  have step : ∀ p : V × Finset V, ∃ w : V, p.1 ∉ F → (w ∉ F ∧ w ∉ p.2 ∧ (w, p.1) ∈ A) := by
    intro p
    by_cases hp : p.1 ∈ F
    · exact ⟨y0, fun h => absurd hp h⟩
    · obtain ⟨w, hw⟩ := ((hinf p.1 hp).sdiff (F ∪ p.2).finite_toSet).nonempty
      refine ⟨w, fun _ => ?_⟩
      have hw1 : (w, p.1) ∈ A := hw.1
      have hw2 : w ∉ F ∪ p.2 := hw.2
      rw [Finset.mem_union, not_or] at hw2
      exact ⟨hw2.1, hw2.2, hw1⟩
  choose nxt hnxt using step
  let seq : ℕ → V × Finset V := fun n =>
    Nat.rec (y0, {y0}) (fun _ p => (nxt p, insert (nxt p) p.2)) n
  have hseqS : ∀ n, seq (n + 1) = (nxt (seq n), insert (nxt (seq n)) (seq n).2) := fun n => rfl
  have hF : ∀ n, (seq n).1 ∉ F := by
    intro n
    induction n with
    | zero => exact hy0
    | succ n ih => rw [hseqS]; exact (hnxt _ ih).1
  have hmem : ∀ n, ∀ m ≤ n, (seq m).1 ∈ (seq n).2 := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := by omega
      exact Finset.mem_singleton_self _
    | succ n ih =>
      intro m hm
      rw [hseqS]
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact Finset.mem_insert_of_mem (ih m (by omega))
      · obtain rfl : m = n + 1 := by omega
        rw [hseqS]
        exact Finset.mem_insert_self _ _
  apply hback
  refine ⟨fun n => (seq n).1, ?_, fun n => ?_⟩
  · have hne : ∀ m n, m < n → (seq m).1 ≠ (seq n).1 := by
      intro m n hmn heq
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h1 := hmem n' m (by omega)
      have h2 := (hnxt (seq n') (hF n')).2.1
      have h3 : (seq (n' + 1)).1 = nxt (seq n') := by rw [hseqS]
      apply h2
      rw [← h3, ← heq]
      exact h1
    intro m n heq
    by_contra hmn
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact hne m n h heq
    · exact hne n m h heq.symm
  · show ((seq (n + 1)).1, (seq n).1) ∈ A
    rw [hseqS]
    exact (hnxt _ (hF n)).2.2

/-- At a vertex with finitely many predecessors only finitely many paths are nontrivial. -/
theorem finite_moving {V I : Type*} (A : Set (V × V)) (c : I → V) (y : V)
    (hy : {z | (z, y) ∈ A}.Finite) (h : PathSystem A c y) : {i | c i ≠ y}.Finite := by
  classical
  obtain ⟨R, hRA, hRw, hRd⟩ := h
  have hlast : ∀ i, ∃ z, c i ≠ y → (z, y) ∈ R i := by
    intro i
    by_cases hi : c i ≠ y
    · rcases (hRw i).cases_tail with h | ⟨z, -, hz⟩
      · exact absurd h.symm hi
      · exact ⟨z, fun _ => hz⟩
    · exact ⟨y, fun h => absurd h hi⟩
  choose z hz using hlast
  refine Set.Finite.of_injOn (f := z) (t := {z | (z, y) ∈ A}) ?_ ?_ hy
  · intro i hi
    exact hRA i (hz i hi)
  · intro i hi j hj hij
    by_contra hne
    have hj' := hz j hj
    rw [← hij] at hj'
    exact Set.disjoint_left.1 (hRd i j hne) (hz i hi) hj'

section Tokens

variable {V I : Type*} (E : Finset (V × V)) (s : I → V) (x : V)

/-- Location of a token: `s i` for an index token, the head for an arc token. -/
def loc : I ⊕ {e // e ∈ E} → V := Sum.elim s (fun e => e.1.2)

/-- Adjacency of the token graph. -/
def Adj (l : I ⊕ {e // e ∈ E}) : I ⊕ {e // e ∈ E} → Prop
  | .inl _ => loc E s l = x
  | .inr e => l = .inr e ∨ e.1.1 = loc E s l

end Tokens

/-- Edge-Menger for finitely many sources, from the cut condition. -/
theorem menger {V I : Type*} [Fintype I] (E : Finset (V × V)) (s : I → V) (x : V)
    (hcut : ∀ W : Set V, x ∉ W → ∃ g : I → V × V,
      (∀ i, s i ∈ W → g i ∈ E ∧ (g i).1 ∈ W ∧ (g i).2 ∉ W) ∧
      (∀ i j, s i ∈ W → s j ∈ W → g i = g j → i = j)) :
    ∃ R : I → Set (V × V), (∀ i, R i ⊆ ↑E) ∧
      (∀ i, Relation.ReflTransGen (fun a b => (a, b) ∈ R i) (s i) x) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) := by
  classical
  let N : I ⊕ {e // e ∈ E} → Finset (I ⊕ {e // e ∈ E}) := fun l =>
    Finset.univ.filter (Adj E s x l)
  have hN : ∀ l τ, τ ∈ N l ↔ Adj E s x l τ := fun l τ => by simp [N]
  have hall : ∀ X : Finset (I ⊕ {e // e ∈ E}), X.card ≤ (X.biUnion N).card := by
    intro X
    by_cases hxW : ∃ l ∈ X, loc E s l = x
    · obtain ⟨l0, hl0, hl0x⟩ := hxW
      apply Finset.card_le_card
      intro τ hτ
      rw [Finset.mem_biUnion]
      cases τ with
      | inl j => exact ⟨l0, hl0, (hN _ _).2 hl0x⟩
      | inr e => exact ⟨Sum.inr e, hτ, (hN _ _).2 (Or.inl rfl)⟩
    · push Not at hxW
      let W : Set V := {v | ∃ l ∈ X, loc E s l = v}
      have hxW' : x ∉ W := fun ⟨l, hl, h⟩ => hxW l hl h
      obtain ⟨g, hg, hginj⟩ := hcut W hxW'
      let φ : I ⊕ {e // e ∈ E} → I ⊕ {e // e ∈ E} := Sum.elim
        (fun i => if h : s i ∈ W then Sum.inr ⟨g i, (hg i h).1⟩ else Sum.inl i) Sum.inr
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro l hl
        have hlX : l ∈ X := by simpa using hl
        show φ l ∈ X.biUnion N
        rw [Finset.mem_biUnion]
        cases l with
        | inl i =>
          have hi : s i ∈ W := ⟨Sum.inl i, hlX, rfl⟩
          obtain ⟨-, ⟨l1, hl1, hl1e⟩, -⟩ := hg i hi
          refine ⟨l1, hl1, (hN _ _).2 ?_⟩
          simp only [φ, Sum.elim_inl, dif_pos hi]
          exact Or.inr hl1e.symm
        | inr e => exact ⟨Sum.inr e, hlX, (hN _ _).2 (Or.inl rfl)⟩
      · intro l hl l' hl' h
        have hlX : l ∈ X := by simpa using hl
        have hlX' : l' ∈ X := by simpa using hl'
        cases l with
        | inl i =>
          have hi : s i ∈ W := ⟨Sum.inl i, hlX, rfl⟩
          cases l' with
          | inl i' =>
            have hi' : s i' ∈ W := ⟨Sum.inl i', hlX', rfl⟩
            simp only [φ, Sum.elim_inl, dif_pos hi, dif_pos hi', Sum.inr.injEq,
              Subtype.mk.injEq] at h
            rw [hginj i i' hi hi' h]
          | inr e' =>
            simp only [φ, Sum.elim_inl, Sum.elim_inr, dif_pos hi, Sum.inr.injEq] at h
            exfalso
            apply (hg i hi).2.2
            refine ⟨Sum.inr e', hlX', ?_⟩
            subst h
            rfl
        | inr e =>
          cases l' with
          | inl i' =>
            have hi' : s i' ∈ W := ⟨Sum.inl i', hlX', rfl⟩
            simp only [φ, Sum.elim_inl, Sum.elim_inr, dif_pos hi', Sum.inr.injEq] at h
            exfalso
            apply (hg i' hi').2.2
            refine ⟨Sum.inr e, hlX, ?_⟩
            subst h
            rfl
          | inr e' =>
            simp only [φ, Sum.elim_inr] at h
            exact h
  obtain ⟨f, hfinj, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hall
  have hf : ∀ l, Adj E s x l (f l) := fun l => (hN _ _).1 (hfN l)
  have hex : ∀ i, ∃ k, 0 < k ∧ ∃ j, f^[k] (Sum.inl i) = Sum.inl j := by
    intro i
    obtain ⟨n, hn, h⟩ := Function.mem_periodicPts.1 (hfinj.mem_periodicPts (Sum.inl i))
    exact ⟨n, hn, i, h⟩
  let m : I → ℕ := fun i => Nat.find (hex i)
  have hm : ∀ i, 0 < m i ∧ ∃ j, f^[m i] (Sum.inl i) = Sum.inl j := fun i => Nat.find_spec (hex i)
  have hmin : ∀ i k, 0 < k → k < m i → ∀ j, f^[k] (Sum.inl i) ≠ Sum.inl j :=
    fun i k hk hkm j h => Nat.find_min (hex i) hkm ⟨hk, j, h⟩
  let R : I → Set (V × V) := fun i => {a | ∃ k, ∃ e : {e // e ∈ E}, 0 < k ∧ k < m i ∧
    f^[k] (Sum.inl i) = Sum.inr e ∧ e.1 = a}
  refine ⟨R, ?_, ?_, ?_⟩
  · rintro i a ⟨k, e, -, -, -, rfl⟩
    exact e.2
  · intro i
    have hw : ∀ k, k < m i → Relation.ReflTransGen (fun a b => (a, b) ∈ R i) (s i)
        (loc E s (f^[k] (Sum.inl i))) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hadj := hf (f^[k] (Sum.inl i))
        have hsucc : f^[k + 1] (Sum.inl i) = f (f^[k] (Sum.inl i)) :=
          Function.iterate_succ_apply' f k (Sum.inl i)
        rw [hsucc]
        rcases hτ : f (f^[k] (Sum.inl i)) with j | e
        · exact absurd (hsucc.trans hτ) (hmin i (k + 1) (by omega) hk j)
        · rw [hτ] at hadj
          rcases hadj with h | h
          · rw [h] at ih'
            exact ih'
          · have hmemR : e.1 ∈ R i := ⟨k + 1, e, by omega, hk, hsucc.trans hτ, rfl⟩
            refine ih'.tail ?_
            show (loc E s (f^[k] (Sum.inl i)), e.1.2) ∈ R i
            rw [← h, Prod.mk.eta]
            exact hmemR
    obtain ⟨hm0, j, hj⟩ := hm i
    have hk := hw (m i - 1) (by omega)
    have hlast : f (f^[m i - 1] (Sum.inl i)) = Sum.inl j := by
      have e1 : m i = (m i - 1) + 1 := by omega
      rw [e1, Function.iterate_succ_apply'] at hj
      exact hj
    have hadj := hf (f^[m i - 1] (Sum.inl i))
    rw [hlast] at hadj
    have hx : loc E s (f^[m i - 1] (Sum.inl i)) = x := hadj
    rw [hx] at hk
    exact hk
  · intro i i' hii'
    rw [Set.disjoint_left]
    rintro a ⟨k, e, hk0, hkm, hke, rfl⟩ ⟨k', e', hk0', hkm', hke', he⟩
    have hee : e' = e := Subtype.ext he
    subst hee
    have aux : ∀ (i i' : I) (k k' : ℕ) (e : {e // e ∈ E}), 0 < k → k ≤ k' → k' < m i' →
        f^[k] (Sum.inl i) = Sum.inr e → f^[k'] (Sum.inl i') = Sum.inr e → i = i' := by
      intro i i' k k' e hk hkk hk' h1 h2
      have h3 : f^[k] (f^[k' - k] (Sum.inl i')) = f^[k] (Sum.inl i) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkk, h1, h2]
      have h4 := hfinj.iterate k h3
      by_cases hkk' : k' - k = 0
      · rw [hkk', Function.iterate_zero, id] at h4
        exact (Sum.inl_injective h4).symm
      · exact absurd h4 (hmin i' (k' - k) (by omega) (by omega) i)
    rcases le_total k k' with h | h
    · exact hii' (aux i i' k k' e' hk0 h hkm' hke hke')
    · exact hii' (aux i' i k' k e' hk0' h hkm hke' hke).symm

theorem sol : type_of% @OMA.S_mo_203311.main := by
  intro V I A s U hback hin hout x
  classical
  by_cases hxU : x ∈ U
  · exact hin x hxU
  have hsys : ∀ y : V, ∃ c : I → V, (∀ i, c i = y → s i = y) ∧ PathSystem A c y := by
    intro y
    by_cases hy : y ∈ U
    · exact ⟨s, fun i h => h, hin y hy⟩
    · obtain ⟨b, hb, hP⟩ := hout y hy
      refine ⟨b, fun i h => ?_, hP⟩
      rcases hb i with h' | h'
      · rw [← h', h]
      · rw [h] at h'
        exact absurd h' hy
  have hmov : ∀ y : V, {z | (z, y) ∈ A}.Finite → {i | s i ≠ y}.Finite := by
    intro y hy
    obtain ⟨c, hc, hP⟩ := hsys y
    refine (finite_moving A c y hy hP).subset ?_
    intro i hi
    have hi' : s i ≠ y := hi
    show c i ≠ y
    exact fun h => hi' (hc i h)
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨fun _ => ∅, fun _ => Set.empty_subset _, fun i => ?_, fun _ _ _ => Set.disjoint_empty _⟩
    obtain rfl : s i = x := Subsingleton.elim _ _
    exact Relation.ReflTransGen.refl
  obtain ⟨y1, -, hy1⟩ := finite_preds A hback ∅ x (Finset.notMem_empty x)
  obtain ⟨y0, hy0⟩ := exists_ne y1
  obtain ⟨y2, hy2F, hy2⟩ := finite_preds A hback {y1} y0 (by simpa using hy0)
  have hy12 : y2 ≠ y1 := by simpa using hy2F
  have hIfin : (Set.univ : Set I).Finite := by
    refine ((hmov y1 hy1).union (hmov y2 hy2)).subset ?_
    intro i _
    rw [Set.mem_union]
    by_cases h : s i = y1
    · right
      show s i ≠ y2
      exact fun h2 => hy12 (h2.symm.trans h)
    · left
      exact h
  haveI : Finite I := Set.finite_univ_iff.mp hIfin
  haveI : Fintype I := Fintype.ofFinite I
  obtain ⟨b, hb, hQ⟩ := hout x hxU
  obtain ⟨RQ, hRQ⟩ := finite_system A b x hQ
  have hPs : ∀ u, ∃ R : I → Finset (V × V), u ∈ U → FinSys A s u R := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨R, hR⟩ := finite_system A s u (hin u hu)
      exact ⟨R, fun _ => hR⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hu⟩
  choose RP hRP using hPs
  let E : Finset (V × V) := (Finset.univ.biUnion RQ) ∪
    ((Finset.univ.filter fun i => b i ∈ U).biUnion fun i => Finset.univ.biUnion (RP (b i)))
  have hEA : (↑E : Set (V × V)) ⊆ A := by
    intro e he
    have he' : e ∈ E := he
    simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter] at he'
    rcases he' with ⟨i, hi⟩ | ⟨i, hiU, j, hj⟩
    · exact hRQ.1 i (Finset.mem_coe.2 hi)
    · exact (hRP (b i) hiU).1 j (Finset.mem_coe.2 hj)
  have hcut : ∀ W : Set V, x ∉ W → ∃ g : I → V × V,
      (∀ i, s i ∈ W → g i ∈ E ∧ (g i).1 ∈ W ∧ (g i).2 ∉ W) ∧
      (∀ i j, s i ∈ W → s j ∈ W → g i = g j → i = j) := by
    intro W hxW
    by_cases hT : ∃ i, b i ∈ U ∧ b i ∉ W
    · obtain ⟨i0, hi0U, hi0W⟩ := hT
      refine cut_of_sys A s s (b i0) (RP (b i0)) (hRP _ hi0U) E W hi0W ?_ (fun i h => h) x
      intro j e he
      simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact Or.inr ⟨i0, hi0U, j, he⟩
    · push Not at hT
      refine cut_of_sys A s b x RQ hRQ E W hxW ?_ ?_ x
      · intro j e he
        simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter]
        exact Or.inl ⟨j, he⟩
      · intro i hi
        rcases hb i with h | h
        · rw [h]
          exact hi
        · exact hT i h
  obtain ⟨R, hRE, hRw, hRd⟩ := menger E s x hcut
  exact ⟨R, fun i => (hRE i).trans hEA, hRw, hRd⟩

end OMA.P_mo_203311

theorem OMA.solution : type_of% @OMA.S_mo_203311.main := OMA.P_mo_203311.sol
