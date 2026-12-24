import OMAStatements.S_mo_373361
import Mathlib
-- Credit: @pankajarm
open Finset

namespace P373361
open OMA.S_mo_373361

variable {I B : Type} [Fintype I] [DecidableEq I] {L : I → Grade I → ℕ} (K : Crystal L B)

lemma stem_lt {i : I} {x : B} (h : K.stem i x ≠ x) : K.gr (K.stem i x) i < K.gr x i := by
  rcases lt_or_eq_of_le (K.lower i x) with h1 | h1
  · exact h1
  · exact absurd (K.unique i _ _ (K.fixed i x) h1) h

lemma stem_top (i : I) : K.stem i K.top = K.top := by
  by_contra h
  have := stem_lt K h
  rw [K.origin] at this
  simp at this

lemma top_mem : ∀ w : List I, K.top ∈ demazure K w
  | [] => by simp [demazure]
  | i::w => by
    show K.stem i K.top ∈ demazure K w
    rw [stem_top]; exact top_mem w

lemma gr_le_L (i : I) (x : B) : K.gr x i ≤ L i (K.gr x) :=
  le_trans (Nat.le_add_right _ _) (K.upper i x)

lemma L_stem (i : I) (x : B) : L i (K.gr (K.stem i x)) = L i (K.gr x) :=
  K.constant i _ _ (fun j hj => K.same i x j hj)

lemma L_upd (K : Crystal L B) (i : I) (b : Grade I) (k : ℕ) : L i (Function.update b i k) = L i b :=
  K.constant i _ _ (fun j hj => by simp [hj])

lemma gr_le_bound : ∀ (w : List I) (x : B), x ∈ demazure K w → ∀ j, K.gr x j ≤ bound L w j
  | [], x, hx, j => by
    simp [demazure] at hx; subst hx; simp [K.origin, bound]
  | i::w, x, hx, j => by
    have hs : K.stem i x ∈ demazure K w := hx
    have ih := gr_le_bound w _ hs
    simp only [bound]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      calc K.gr x j ≤ L j (K.gr x) := gr_le_L K j x
        _ = L j (K.gr (K.stem j x)) := (L_stem K j x).symm
        _ ≤ L j (bound L w) := K.monotone j ih
    · rw [Function.update_of_ne hj, ← K.same i x j hj]; exact ih j

lemma gr_eq_upd {i : I} {b : Grade I} {y : B} (h1 : ∀ j, j ≠ i → K.gr y j = b j) :
    K.gr y = Function.update b i (K.gr y i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h1 j hj]

lemma fin_gr (c : Grade I) : Set.Finite {x | K.gr x = c} := K.finite c

/-- elements of `demazure K w` in grade `update b i k`, split by being a string top -/
def Tset (w : List I) (i : I) (b : Grade I) (k : ℕ) : Set B :=
  {x | x ∈ demazure K w ∧ K.gr x = Function.update b i k ∧ K.stem i x = x}

def NTset (w : List I) (i : I) (b : Grade I) (k : ℕ) : Set B :=
  {x | x ∈ demazure K w ∧ K.gr x = Function.update b i k ∧ K.stem i x ≠ x}

def Nset (w : List I) (i : I) (b : Grade I) (k : ℕ) : Set B :=
  {x | x ∈ demazure K w ∧ K.gr x = Function.update b i k}

lemma N_split (w : List I) (i : I) (b : Grade I) (k : ℕ) :
    (Nset K w i b k).ncard = (Tset K w i b k).ncard + (NTset K w i b k).ncard := by
  have hfin : (Nset K w i b k).Finite :=
    (fin_gr K (Function.update b i k)).subset (fun x hx => hx.2)
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Nset K w i b k) {x | K.stem i x = x} hfin
  rw [← this]
  congr 2
  · ext x; simp [Nset, Tset, and_assoc]; tauto
  · ext x; simp [Nset, NTset, and_assoc]; tauto

lemma partner (hS : Strings K) (w : List I) (i : I) (b : Grade I) (k1 k2 : ℕ)
    (hk : k1 + k2 = L i b + 1) (x : B) (hx : x ∈ NTset K w i b k1) :
    ∃ y, K.stem i y = K.stem i x ∧ y ∈ NTset K w i b k2 := by
  obtain ⟨hxD, hxg, hxn⟩ := hx
  have hlt := stem_lt K hxn
  have hup := K.upper i x
  have hxi : K.gr x i = k1 := by rw [hxg]; simp
  have hL : L i (K.gr x) = L i b := by rw [hxg, L_upd K]
  rw [hxi, hL] at hup
  rw [hxi] at hlt
  obtain ⟨y, hy1, hy2⟩ := K.complete i x k2 (by omega) (by rw [hL]; omega)
  refine ⟨y, hy1, (hS w i x hxD).2 hxn y hy1, ?_, ?_⟩
  · have : ∀ j, j ≠ i → K.gr y j = b j := by
      intro j hj
      rw [← K.same i y j hj, hy1, K.same i x j hj, hxg]; simp [hj]
    rw [gr_eq_upd K this, hy2]
  · intro h
    have e : K.gr (K.stem i x) i = k2 := by rw [← hy1, h, hy2]
    omega

lemma NT_swap (hS : Strings K) (w : List I) (i : I) (b : Grade I) (k1 k2 : ℕ)
    (hk : k1 + k2 = L i b + 1) :
    (NTset K w i b k1).ncard = (NTset K w i b k2).ncard := by
  classical
  apply Set.ncard_congr (fun x hx => Classical.choose (partner K hS w i b k1 k2 hk x hx))
  · intro x hx; exact (Classical.choose_spec (partner K hS w i b k1 k2 hk x hx)).2
  · intro x1 x2 hx1 hx2 he
    have e1 := (Classical.choose_spec (partner K hS w i b k1 k2 hk x1 hx1)).1
    have e2 := (Classical.choose_spec (partner K hS w i b k1 k2 hk x2 hx2)).1
    apply K.unique i x1 x2
    · rw [← e1, ← e2, he]
    · rw [hx1.2.1, hx2.2.1]
  · intro y hy
    obtain ⟨x, hx1, hx2⟩ := partner K hS w i b k2 k1 (by omega) y hy
    refine ⟨x, hx2, ?_⟩
    have e1 := (Classical.choose_spec (partner K hS w i b k1 k2 hk x hx2)).1
    apply K.unique i
    · rw [e1, hx1]
    · rw [(Classical.choose_spec (partner K hS w i b k1 k2 hk x hx2)).2.2.1, hy.2.1]

lemma NT_zero (w : List I) (i : I) (b : Grade I) : (NTset K w i b 0).ncard = 0 := by
  rw [show NTset K w i b 0 = (∅ : Set B) from ?_, Set.ncard_empty]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hg, hn⟩
  have := stem_lt K hn
  rw [hg] at this; simp at this

lemma T_high (w : List I) (i : I) (b : Grade I) (k : ℕ) (hk : L i b < k + k) :
    (Tset K w i b k).ncard = 0 := by
  rw [show Tset K w i b k = (∅ : Set B) from ?_, Set.ncard_empty]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hg, hn⟩
  have := K.upper i x
  rw [hn, hg, L_upd K] at this; simp at this; omega

lemma telescope (hS : Strings K) (w : List I) (i : I) (b : Grade I) :
    ∀ m, m + m ≤ L i b →
      ∑ t ∈ range (m+1), (Nset K w i b t).ncard =
        ∑ t ∈ range (m+1), (Tset K w i b t).ncard +
          ∑ t ∈ range m, (Nset K w i b (L i b - t)).ncard
  | 0, _ => by simp [N_split, NT_zero]
  | m+1, hm => by
    have ih := telescope hS w i b m (by omega)
    have h1 := sum_range_succ (fun t => (Nset K w i b t).ncard) (m+1)
    have h2 := sum_range_succ (fun t => (Tset K w i b t).ncard) (m+1)
    have h3 := sum_range_succ (fun t => (Nset K w i b (L i b - t)).ncard) m
    have h4 := N_split K w i b (m+1)
    have h5 := N_split K w i b (L i b - m)
    have h6 := T_high K w i b (L i b - m) (by omega)
    have h7 := NT_swap K hS w i b (m+1) (L i b - m) (by omega)
    omega

def Uset (w : List I) (i : I) (b : Grade I) (m : ℕ) : Set B :=
  {s | s ∈ demazure K w ∧ K.stem i s = s ∧ ∃ h, h ≤ m ∧ K.gr s = Function.update b i h}

lemma U_count (w : List I) (i : I) (b : Grade I) : ∀ m,
    (Uset K w i b m).Finite ∧ (Uset K w i b m).ncard = ∑ t ∈ range (m+1), (Tset K w i b t).ncard
  | 0 => by
    have : Uset K w i b 0 = Tset K w i b 0 := by
      ext x; simp [Uset, Tset]; tauto
    rw [this]
    refine ⟨(fin_gr K (Function.update b i 0)).subset (fun x hx => hx.2.1), by simp⟩
  | m+1 => by
    obtain ⟨hf, hc⟩ := U_count w i b m
    have hT : (Tset K w i b (m+1)).Finite :=
      (fin_gr K (Function.update b i (m+1))).subset (fun x hx => hx.2.1)
    have he : Uset K w i b (m+1) = Uset K w i b m ∪ Tset K w i b (m+1) := by
      ext x
      simp only [Uset, Tset, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨h1, h2, h, hh, h3⟩
        rcases Nat.lt_or_ge h (m+1) with hl | hl
        · exact Or.inl ⟨h1, h2, h, by omega, h3⟩
        · right; refine ⟨h1, ?_, h2⟩
          rw [h3, show h = m+1 by omega]
      · rintro (⟨h1, h2, h, hh, h3⟩ | ⟨h1, h3, h2⟩)
        · exact ⟨h1, h2, h, by omega, h3⟩
        · exact ⟨h1, h2, m+1, le_rfl, h3⟩
    have hd : Disjoint (Uset K w i b m) (Tset K w i b (m+1)) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, -, h, hh, h3⟩ ⟨-, h4, -⟩
      rw [h3] at h4
      have := congrFun h4 i
      simp at this; omega
    rw [he]
    refine ⟨hf.union hT, ?_⟩
    rw [Set.ncard_union_eq hd hf hT, hc, sum_range_succ _ (m+1)]

lemma mult_eq (hS : Strings K) (w : List I) (i : I) (b : Grade I) (hb : b i ≤ L i b) :
    OMA.S_mo_373361.multiplicity K (i::w) b =
      ∑ t ∈ range (min (b i) (L i b - b i) + 1), (Tset K w i b t).ncard := by
  rw [← (U_count K w i b _).2]
  unfold OMA.S_mo_373361.multiplicity
  show Set.ncard {x | x ∈ demazure K (i::w) ∧ K.gr x = b} = _
  apply Set.ncard_congr (fun x _ => K.stem i x)
  · rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, K.fixed i x, K.gr (K.stem i x) i, ?_, ?_⟩
    · have h1 := K.lower i x
      have h2 := K.upper i x
      rw [hx2] at h1 h2
      omega
    · apply gr_eq_upd K
      intro j hj
      rw [K.same i x j hj, hx2]
  · rintro x1 x2 ⟨-, h1⟩ ⟨-, h2⟩ he
    exact K.unique i x1 x2 he (by rw [h1, h2])
  · rintro s ⟨hs1, hs2, h, hh, hs3⟩
    have hsi : K.gr s i = h := by rw [hs3]; simp
    obtain ⟨y, hy1, hy2⟩ := K.complete i s (b i) (by rw [hs2, hsi]; omega)
      (by rw [hs2, hsi, hs3, L_upd K]; omega)
    rw [hs2] at hy1
    refine ⟨y, ⟨?_, ?_⟩, hy1⟩
    · show K.stem i y ∈ demazure K w
      rw [hy1]; exact hs1
    · have : ∀ j, j ≠ i → K.gr y j = b j := by
        intro j hj
        rw [← K.same i y j hj, hy1, hs3]; simp [hj]
      rw [gr_eq_upd K this, hy2]; simp

lemma mult_zero (w : List I) (b : Grade I) (h : ∀ x, x ∈ demazure K w → K.gr x ≠ b) :
    OMA.S_mo_373361.multiplicity K w b = 0 := by
  unfold OMA.S_mo_373361.multiplicity
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨x, h1, h2⟩
  exact h x h1 h2

lemma mult_count (hS : Strings K) : ∀ w b, OMA.S_mo_373361.multiplicity K w b = count L w b
  | [], b => by
    unfold OMA.S_mo_373361.multiplicity count
    by_cases hb : ∀ i, b i = 0
    · rw [if_pos hb]
      have : b = K.gr K.top := by funext i; rw [K.origin, hb]; rfl
      subst this
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨K.top, by simp [demazure], rfl⟩, ?_⟩
      rintro ⟨y, hy1, hy2⟩
      simp [demazure] at hy1
      subst hy1; rfl
    · rw [if_neg hb, Nat.card_eq_zero]
      left; constructor
      rintro ⟨x, hx1, hx2⟩
      simp [demazure] at hx1
      subst hx1
      apply hb; intro i; rw [← hx2, K.origin]; rfl
  | i::w, b => by
    unfold count
    simp only
    split_ifs with hc
    · rw [mult_eq K hS w i b hc.2]
      have hm : min (b i) (L i b - b i) + min (b i) (L i b - b i) ≤ L i b := by omega
      have ht := telescope K hS w i b _ hm
      have e1 : ∀ t, count L w (Function.update b i t) = (Nset K w i b t).ncard := by
        intro t
        rw [← mult_count hS w]
        unfold OMA.S_mo_373361.multiplicity
        rfl
      simp only [e1]
      omega
    · apply mult_zero
      intro x hx hg
      apply hc
      refine ⟨fun j => hg ▸ gr_le_bound K _ x hx j, ?_⟩
      have := gr_le_L K i x
      rw [hg] at this; exact this


def run (K : Crystal L B) : List I → B → B
  | [], x => x
  | j::l, x => run K l (K.stem j x)

lemma mem_append : ∀ (l r : List I) (x : B),
    x ∈ demazure K (l ++ r) ↔ run K l x ∈ demazure K r
  | [], r, x => Iff.rfl
  | j::l, r, x => mem_append l r (K.stem j x)

lemma run_le : ∀ (l : List I) (x : B) (k : I), K.gr (run K l x) k ≤ K.gr x k
  | [], x, k => le_rfl
  | j::l, x, k => by
    refine le_trans (run_le l _ k) ?_
    by_cases hk : k = j
    · subst hk; exact K.lower k x
    · rw [K.same j x k hk]

lemma off_le {i : I} {b c : Grade I} (h : ∀ k, b k ≤ c k) : off i b ≤ off i c :=
  Finset.sum_le_sum (fun k _ => h k)

lemma off_run (i : I) : ∀ (l : List I) (x : B), K.stem i x = x →
    (run K l x = x ∧ ∀ j ∈ l, j ≠ i → K.stem j x = x) ∨
      off i (K.gr (run K l x)) < off i (K.gr x)
  | [], x, _ => Or.inl ⟨rfl, by simp⟩
  | j::l, x, hx => by
    by_cases h1 : K.stem j x = x
    · have ih := off_run i l x hx
      simp only [run, h1]
      rcases ih with ⟨h2, h3⟩ | h2
      · left
        refine ⟨h2, ?_⟩
        intro j' hj' hne
        rcases List.mem_cons.mp hj' with e | e
        · subst e; exact h1
        · exact h3 j' e hne
      · exact Or.inr h2
    · right
      have hji : j ≠ i := by rintro rfl; exact h1 hx
      simp only [run]
      refine lt_of_le_of_lt (off_le (run_le K l _)) ?_
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hk : k = j
        · subst hk; exact K.lower k x
        · rw [K.same j x k hk]
      · exact ⟨j, by simp [hji], stem_lt K h1⟩

lemma off_stem (i : I) (x : B) : off i (K.gr (K.stem i x)) = off i (K.gr x) :=
  Finset.sum_congr rfl (fun k hk => K.same i x k (Finset.ne_of_mem_erase hk))

lemma sched_mem (i : I) (w : List I) (b : Grade I) (hcov : covered i w b) :
    ∀ d (x : B), (∀ k, K.gr x k ≤ b k) → off i (K.gr x) ≤ d →
      x ∈ demazure K (schedule i w d)
  | 0, x, _, hoff => by
    show K.stem i x ∈ demazure K []
    simp only [demazure, Set.mem_singleton_iff]
    by_contra hne
    obtain ⟨k, hk⟩ := K.up _ hne
    have hki : k ≠ i := by rintro rfl; exact hk (K.fixed k x)
    have h1 := stem_lt K hk
    have h2 : K.gr (K.stem i x) k = 0 := by
      rw [K.same i x k hki]
      have : off i (K.gr x) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp this) k (by simp [hki])
    omega
  | d+1, x, hb, hoff => by
    show K.stem i x ∈ demazure K (w ++ schedule i w d)
    rw [mem_append]
    rcases off_run K i w (K.stem i x) (K.fixed i x) with ⟨h1, h2⟩ | h1
    · rw [h1]
      have htop : K.stem i x = K.top := by
        by_contra hne
        obtain ⟨k, hk⟩ := K.up _ hne
        have hki : k ≠ i := by rintro rfl; exact hk (K.fixed k x)
        have h3 := stem_lt K hk
        have h4 : 0 < b k := by
          have := hb k
          rw [← K.same i x k hki] at this
          omega
        exact hk (h2 k (hcov k hki h4) hki)
      rw [htop]; exact top_mem K _
    · apply sched_mem i w b hcov d
      · intro k
        refine le_trans (run_le K w _ k) (le_trans ?_ (hb k))
        by_cases hk : k = i
        · subst hk; exact K.lower k x
        · rw [K.same i x k hk]
      · rw [off_stem] at h1
        omega

lemma sched_len (i : I) (w : List I) : ∀ d,
    (schedule i w d).length = (w.length + 1) * d + 1
  | 0 => by simp [schedule]
  | d+1 => by
    simp only [schedule, List.length_cons, List.length_append, sched_len i w d]
    ring

theorem part1 : ∀ {I B : Type} [Fintype I] [DecidableEq I]
      {L : I → Grade I → ℕ} (K : Crystal L B), Strings K →
      (∀ w b, OMA.S_mo_373361.multiplicity K w b = count L w b) ∧
      ∀ i w b, covered i w b →
        (schedule i w (off i b)).length = (w.length + 1) * off i b + 1 ∧
        (∀ x, K.gr x = b → x ∈ demazure K (schedule i w (off i b))) ∧
        full K b = count L (schedule i w (off i b)) b := by
  intro I B _ _ L K hS
  refine ⟨mult_count K hS, fun i w b hcov => ⟨sched_len i w _, ?_, ?_⟩⟩
  · intro x hx
    exact sched_mem K i w b hcov _ x (fun k => by rw [hx]) (by rw [hx])
  · rw [← mult_count K hS]
    unfold full OMA.S_mo_373361.multiplicity
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x => ⟨fun h => ⟨sched_mem K i w b hcov _ x
      (fun k => by rw [h]) (by rw [h]), h⟩, fun h => h.2⟩)

end P373361

theorem OMA.solution : type_of% @OMA.S_mo_373361.main := by
  refine ⟨P373361.part1, ⟨by decide, by decide⟩, ?_⟩
  intro B K hS
  obtain ⟨h1, h2⟩ := P373361.part1 K hS
  refine ⟨by rw [h1]; decide, ?_⟩
  have hc : OMA.S_mo_373361.covered true [false] OMA.S_mo_373361.beta := by
    intro j hj _
    cases j
    · simp
    · exact absurd rfl hj
  rw [(h2 true [false] _ hc).2.2]
  decide
