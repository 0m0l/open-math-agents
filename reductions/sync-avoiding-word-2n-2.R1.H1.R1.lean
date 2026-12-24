import OMAReductions.R_sync_avoiding_word_2n_2_R1

/-!
# A quadratic alphabet suffices

Credit: @qixingyiguan. Parent reduction by @Qwert-ly (#353551).

For each unordered pair keep a first step towards a simultaneous visit
to a root. For each non-root state keep a last step on a shortest path
from the root. These can share a square table of slots. The resulting
machine still synchronizes and is strongly connected. Repeated letters
are harmless. Thus only three fixed finite sizes remain.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1
open OMA.S_sync_avoiding_word_2n_2

def H1 : Prop :=
  ∀ δ : Aut 5 25, Strong δ → (∃ w, Reset δ w) →
    (∀ a, 4 ≤ (Finset.univ.image (fun p => δ p a)).card) →
    ∀ q, ∃ w : List (Fin 25), w.length ≤ 8 ∧ ∀ p, act δ w p ≠ q

def H2 : Prop :=
  ∀ δ : Aut 6 36, Strong δ → (∃ w, Reset δ w) →
    (∀ a, 4 ≤ (Finset.univ.image (fun p => δ p a)).card) →
    ∀ q, ∃ w : List (Fin 36), w.length ≤ 10 ∧ ∀ p, act δ w p ≠ q

def H3 : Prop :=
  ∀ δ : Aut 7 49, Strong δ → (∃ w, Reset δ w) →
    (∀ a, 4 ≤ (Finset.univ.image (fun p => δ p a)).card) →
    ∀ q, ∃ w : List (Fin 49), w.length ≤ 12 ∧ ∀ p, act δ w p ≠ q

lemma joinWords {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

lemma shortest {α : Type} (P : List α → Prop) (h : ∃ w, P w) :
    ∃ w, P w ∧ ∀ v, P v → w.length ≤ v.length := by
  classical
  obtain ⟨u, hu⟩ := h
  have ex : ∃ d : ℕ, ∃ w, P w ∧ w.length = d := ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec ex
  exact ⟨w, hw, fun v hv => he.le.trans (Nat.find_min' ex ⟨v, hv, rfl⟩)⟩

lemma collectStates {n k : ℕ} (δ : Aut n k) (o : Fin n)
    (pairs : ∀ x y, ∃ w, act δ w x = o ∧ act δ w y = o)
    (S : Finset (Fin n)) : ∃ w, ∀ x ∈ S, act δ w x = o := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert x S _ ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv, ho⟩ := pairs (act δ u x) o
    refine ⟨u ++ v, fun y hy => ?_⟩
    rw [joinWords]
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hv
    · rw [hu y h]; exact ho

lemma trim {n k : ℕ} (δ : Aut n k) (o : Fin n) (pad : Fin k)
    (hs : Strong δ) (hr : ∃ w, Reset δ w) :
    ∃ f : Fin (n * n) → Fin k,
      Strong (fun p i => δ p (f i)) ∧ ∃ w, Reset (fun p i => δ p (f i)) w := by
  classical
  obtain ⟨u, r, hu⟩ := hr
  obtain ⟨v, hv⟩ := hs r o
  have allRoot (p : Fin n) : act δ (u ++ v) p = o := by
    rw [joinWords, hu p, hv]
  -- Each selected letter reduces the length of any witness for this pair.
  have chooseIn (x y : Fin n) : ∃ a : Fin k, ∀ w : List (Fin k),
      act δ w x = o → act δ w y = o →
      (x = o ∧ y = o) ∨ ∃ t : List (Fin k), t.length < w.length ∧
        act δ t (δ x a) = o ∧ act δ t (δ y a) = o := by
    obtain ⟨z, hz, hm⟩ := shortest (fun z => act δ z x = o ∧ act δ z y = o)
      ⟨u ++ v, allRoot x, allRoot y⟩
    cases z with
    | nil => exact ⟨pad, fun _ _ _ => Or.inl hz⟩
    | cons a t =>
      refine ⟨a, fun w hx hy => Or.inr ⟨t, ?_, hz⟩⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (hm w ⟨hx, hy⟩)
  have chooseOut (y : Fin n) : ∃ a : Fin k, ∀ w : List (Fin k),
      act δ w o = y → y = o ∨ ∃ t : List (Fin k),
        t.length < w.length ∧ δ (act δ t o) a = y := by
    obtain ⟨z, hz, hm⟩ := shortest (fun z => act δ z o = y) (hs o y)
    induction z using List.reverseRecOn with
    | nil => exact ⟨pad, fun _ _ => Or.inl hz.symm⟩
    | append_singleton t a _ =>
      refine ⟨a, fun w hw => Or.inr ⟨t, ?_, ?_⟩⟩
      · have h := hm w hw
        rw [List.length_append, List.length_singleton] at h
        exact h
      · rw [joinWords] at hz
        exact hz
  choose first hfirst using chooseIn
  choose last hlast using chooseOut
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  -- The (y,o) slots for y ≠ o are free: the reversed pair (o,y) suffices.
  let f : Fin (n * n) → Fin k := fun i =>
    if (e.symm i).2 = o ∧ (e.symm i).1 ≠ o then last (e.symm i).1
    else first (e.symm i).1 (e.symm i).2
  let D : Aut n (n * n) := fun p i => δ p (f i)
  have step (x y : Fin n) (w : List (Fin k)) (hx : act δ w x = o) (hy : act δ w y = o) :
      (x = o ∧ y = o) ∨ ∃ i : Fin (n * n), ∃ t : List (Fin k),
        t.length < w.length ∧ act δ t (D x i) = o ∧ act δ t (D y i) = o := by
    by_cases h : y = o ∧ x ≠ o
    · rcases hfirst y x w hy hx with hb | ⟨t, ht, hty, htx⟩
      · exact Or.inl hb.symm
      · have he : f (e (y,x)) = first y x := by simp [f, h.2]
        refine Or.inr ⟨e (y,x), t, ht, ?_⟩
        simp only [D, he]
        exact ⟨htx, hty⟩
    · rcases hfirst x y w hx hy with hb | ⟨t, ht, htx, hty⟩
      · exact Or.inl hb
      · have he : f (e (x,y)) = first x y := by simp only [f, Equiv.symm_apply_apply, if_neg h]
        refine Or.inr ⟨e (x,y), t, ht, ?_⟩
        simp only [D, he]
        exact ⟨htx, hty⟩
  have inward (d : ℕ) : ∀ x y (w : List (Fin k)), w.length = d →
      act δ w x = o → act δ w y = o → ∃ z, act D z x = o ∧ act D z y = o := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x y w hd hx hy
      rcases step x y w hx hy with h | ⟨i, t, ht, htx, hty⟩
      · exact ⟨[], h⟩
      · obtain ⟨z, hz⟩ := ih t.length (ht.trans_le hd.le) _ _ t rfl htx hty
        exact ⟨i :: z, hz⟩
  have outward (d : ℕ) : ∀ y (w : List (Fin k)), w.length = d →
      act δ w o = y → ∃ z, act D z o = y := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro y w hd hw
      rcases hlast y w hw with h | ⟨t, ht, hty⟩
      · exact ⟨[], h.symm⟩
      · by_cases h : y = o
        · exact ⟨[], h.symm⟩
        obtain ⟨z, hz⟩ := ih t.length (ht.trans_le hd.le) _ t rfl rfl
        have he : f (e (y,o)) = last y := by simp [f, h]
        refine ⟨z ++ [e (y,o)], ?_⟩
        rw [joinWords, hz]
        change δ (act δ t o) (f (e (y,o))) = y
        rw [he, hty]
  obtain ⟨b, hb⟩ := collectStates D o
    (fun x y => inward _ x y (u ++ v) rfl (allRoot x) (allRoot y)) Finset.univ
  refine ⟨f, ?_, b, o, fun p => hb p (Finset.mem_univ p)⟩
  intro x y
  obtain ⟨w, hw⟩ := hs o y
  obtain ⟨z, hz⟩ := outward _ y w rfl hw
  change ∃ t, act D t x = y
  exact ⟨b ++ z, by rw [joinWords, hb x (Finset.mem_univ x), hz]⟩

lemma translate {n k l : ℕ} (δ : Aut n k) (f : Fin l → Fin k) (w : List (Fin l)) (p : Fin n) :
    act δ (w.map f) p = act (fun x a => δ x (f a)) w p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (δ p (f a))

theorem main : H1 → H2 → H3 → OMA.R_sync_avoiding_word_2n_2_R1.H1 := by
  intro h5 h6 h7 n k δ hn hn' hs hr rank q
  let o : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ne : o ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have big : 5 ≤ n := by
    by_contra h
    have onto (w : List (Fin k)) : Function.Surjective (act δ w) := by
      induction w with
      | nil => exact Function.surjective_id
      | cons a w ih =>
        have full : Finset.univ.image (fun p => δ p a) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, Fintype.card_fin]
          exact le_trans (by omega : n ≤ 4) (rank a)
        intro y
        obtain ⟨x, hx⟩ := ih y
        have mem : x ∈ Finset.univ.image (fun p => δ p a) := full.symm ▸ Finset.mem_univ x
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp mem
        exact ⟨p, (congrArg (act δ w) hp).trans hx⟩
    obtain ⟨w, r, hw⟩ := hr
    obtain ⟨x, hx⟩ := onto w o
    obtain ⟨y, hy⟩ := onto w b
    exact ne (hx.symm.trans ((hw x).trans ((hw y).symm.trans hy)))
  have pad : Nonempty (Fin k) := by
    obtain ⟨w, hw⟩ := hs o b
    cases w with
    | nil => exact (ne hw).elim
    | cons a _ => exact ⟨a⟩
  obtain ⟨f, hs', hr'⟩ := trim δ o (Classical.choice pad) hs hr
  let D : Aut n (n * n) := fun p a => δ p (f a)
  have small : ∀ m : ℕ, 5 ≤ m → m ≤ 7 → ∀ A : Aut m (m * m),
      Strong A → (∃ w, Reset A w) → (∀ a, 4 ≤ (Finset.univ.image (fun p => A p a)).card) →
      ∀ y, ∃ w : List (Fin (m * m)), w.length ≤ 2 * m - 2 ∧ ∀ p, act A w p ≠ y := by
    intro m lo hi
    have cases' : m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases cases' with rfl | rfl | rfl
    · exact h5
    · exact h6
    · exact h7
  obtain ⟨w, hw, av⟩ := small n big hn' D hs' hr' (fun i => rank (f i)) q
  refine ⟨w.map f, by simpa only [List.length_map] using hw, fun p => ?_⟩
  rw [translate]
  exact av p

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1

