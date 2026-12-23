import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

/-! After 1,2 every next pick x passes the turn. For x ≥ 4, answering x-1
ties the scores. For x = 3, answering 4 leaves deficit two on a full tail.
The first family has no score parameter and the second has no interior holes.
The exceptional small games are discharged here.

The score-shift, outcome and finite evaluator lemmas below are adapted from
@amtamasi's reduction #121044, reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H2.R1.lean
(blob 00da431432b7c5960b1d877db9a5ccbb37031ae9), incorporating @louis-co's
move lemmas from #117541. The parent reduction is @bodomain's #154144.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1
open CatchUp
open OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

/-- A tied game with a consecutive pair removed from the tail. -/
def H1 : Prop :=
  ∀ N : ℕ, 11 ≤ N → Even (N * (N + 1) / 2) →
    ∀ x : ℕ, 4 ≤ x → x ≤ N →
      valueAux (((Finset.Icc 3 N).erase x).erase (x - 1)) 0 0 false ≠ .win

/-- One unpunctured tail, with the player to move two behind. -/
def H2 : Prop :=
  ∀ N : ℕ, 11 ≤ N → Even (N * (N + 1) / 2) →
    valueAux (Finset.Icc 5 N) 0 2 false ≠ .win

namespace Replies
lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]
lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map_of_mem hmem)
  simp only [Bool.false_eq_true, ↓reduceIte] at hout
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout
end Replies

/-- The two threshold tests are exact: the current player is nonlosing, or
the current player is nonwinning. The latter test quantifies over every move. -/
lemma thresholds_exact
    (ev : ℕ → List ℕ → ℕ → Bool → Bool)
    (zero : ∀ l d t, ev 0 l d t = (!t || d == 0))
    (succ : ∀ n (l : List ℕ) d (t : Bool), ev (n+1) l d t =
      if l.sum < d then !t else
      let next := fun x =>
        if d ≤ x then ev n (l.erase x) (x-d) (!t)
        else ev n (l.erase x) (d-x) t
      if t then l.any next else l.all next)
    (n : ℕ) : ∀ (l : List ℕ), l.Nodup → l.length = n → ∀ d (t : Bool),
    ev n l d t = true ↔
    valueAux l.toFinset 0 d false ≠ (if t then .loss else .win) := by
  induction n with
  | zero =>
    intro l _ hlen d t
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [zero, valueAux]
    cases t <;> cases d <;> simp
  | succ n ih =>
    intro l hn hlen d t
    have ne : l.toFinset ≠ ∅ := by
      rw [Ne, List.toFinset_eq_empty_iff]
      rintro rfl
      simp at hlen
    have sum : l.toFinset.sum (fun x => x) = l.sum := by
      rw [List.sum_toFinset _ hn, List.map_id']
    rw [succ, valueAux]
    simp only [ne, if_false, Nat.zero_add, sum, Bool.false_eq_true]
    by_cases prune : l.sum < d
    · cases t <;> simp [prune]
    simp only [prune, if_false]
    have step (x : ℕ) (hx : x ∈ l) (u : Bool) :
        (if d ≤ x then ev n (l.erase x) (x-d) (!u)
         else ev n (l.erase x) (d-x) u) = true ↔
        (if x ≥ d then (valueAux (l.toFinset.erase x) d x false).neg
         else valueAux (l.toFinset.erase x) x d false) ≠ (if u then .loss else .win) := by
      have len : (l.erase x).length = n := by rw [List.length_erase_of_mem hx]; omega
      have seteq : (l.erase x).toFinset = l.toFinset.erase x := by
        ext y
        simp [hn.mem_erase_iff]
      by_cases h : d ≤ x
      · rw [if_pos h, if_pos h, ih _ (hn.erase _) len, seteq,
            Replies.valueAux_shift_sub _ _ _ h false]
        cases u <;> cases valueAux (l.toFinset.erase x) 0 (x-d) false <;> decide
      · rw [if_neg h, if_neg h, ih _ (hn.erase _) len, seteq,
            Replies.valueAux_shift_sub _ x d (by omega) false]
    cases t with
    | true =>
      simp only [if_true, List.any_eq_true, ne_eq, Replies.best_eq_loss_iff,
        List.forall_mem_map, Finset.mem_toList, Finset.mem_attach, forall_const]
      constructor
      · rintro ⟨x,hx,ok⟩ h
        exact ((step x hx true).1 ok) (h ⟨x, List.mem_toFinset.mpr hx⟩)
      · intro h
        by_contra none
        apply h
        rintro ⟨x,hx⟩
        by_contra good
        exact none ⟨x, List.mem_toFinset.mp hx, (step x (List.mem_toFinset.mp hx) true).2 good⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, List.all_eq_true, ne_eq, Replies.best_eq_win_iff,
        List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
      constructor
      · rintro h ⟨⟨x,hx⟩,eq⟩
        exact ((step x (List.mem_toFinset.mp hx) false).1 (h x (List.mem_toFinset.mp hx))) eq
      · intro h x hx
        apply (step x hx false).2
        intro eq
        exact h ⟨⟨x,List.mem_toFinset.mpr hx⟩,eq⟩

lemma checked_openings (N : ℕ) (ok :
    (List.range' 1 N).all (fun x => (Nat.rec (motive := fun _ => List ℕ → ℕ → Bool → Bool)
  (fun _ d t => !t || d == 0)
  (fun _ prev l d t =>
    if l.sum < d then !t else
    let next := fun x => if d ≤ x then prev (l.erase x) (x-d) (!t)
                         else prev (l.erase x) (d-x) t
    if t then l.any next else l.all next))
      (N-1) ((List.range' 1 N).erase x) x true) = true) :
    ∀ x ∈ Finset.Icc 1 N, valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ .loss := by
  intro x hx
  let l := List.range' 1 N
  have fs : l.toFinset = Finset.Icc 1 N := by
    ext a
    simp only [l, List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  have hnd : l.Nodup := List.nodup_range'
  have hm : x ∈ l := List.mem_toFinset.mp (fs.symm ▸ hx)
  have el : (l.erase x).toFinset = (Finset.Icc 1 N).erase x := by
    rw [← fs]
    ext y
    simp [hnd.mem_erase_iff]
  have len : (l.erase x).length = N-1 := by
    rw [List.length_erase_of_mem hm]; simp [l]
  have h := (thresholds_exact (Nat.rec (motive := fun _ => List ℕ → ℕ → Bool → Bool)
  (fun _ d t => !t || d == 0)
  (fun _ prev l d t =>
    if l.sum < d then !t else
    let next := fun x => if d ≤ x then prev (l.erase x) (x-d) (!t)
                         else prev (l.erase x) (d-x) t
    if t then l.any next else l.all next)) (by intros; rfl) (by intros; rfl)
    (N-1) (l.erase x) (hnd.erase x) len x true).1 (List.all_eq_true.mp ok x hm)
  simpa only [el, if_true] using h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem small_openings (N : ℕ) (hN : N ≤ 10) (even : Even (N * (N + 1) / 2)) :
    ∀ x ∈ Finset.Icc 1 N, valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ .loss := by
  have eligible : N = 0 ∨ N = 3 ∨ N = 4 ∨ N = 7 ∨ N = 8 := by
    interval_cases N <;> first | omega | norm_num [Nat.even_iff] at even
  apply checked_openings
  rcases eligible with h|h|h|h|h <;> subst N <;> decide

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2.H2 := by
  intro tied tail N even hN
  by_cases small : N ≤ 10
  · have safe := small_openings N small even 1 (mem_Icc_one N 1 (by omega) (by omega))
    have hm := mem_erase_Icc N 2 1 (by omega) (by omega) (by omega)
    rw [valueAux_unfold _ _ _ (Finset.ne_empty_of_mem hm) (by
      have := sum_erase_one_ge_one hN
      omega)] at safe
    by_contra! bad
    apply safe
    apply (Replies.best_eq_loss_iff _).2
    intro o ho
    obtain ⟨⟨b,hb⟩, _, rfl⟩ := List.mem_map.mp ho
    have hpos := (Finset.mem_Icc.mp (Finset.mem_erase.mp hb).2).1
    simp only [Bool.false_eq_true, if_false, Nat.zero_add, ge_iff_le, hpos,
      if_true, Replies.neg_eq_loss_iff]
    exact bad b hb
  have large : 11 ≤ N := by omega
  refine ⟨2, mem_erase_Icc N 2 1 (by omega) (by omega) (by omega), ?_⟩
  have eq : ((Finset.Icc 1 N).erase 1).erase 2 = Finset.Icc 3 N := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [eq, Replies.valueAux_shift_sub _ 1 2 (by omega) false]
  have hm : 3 ∈ Finset.Icc 3 N := by simp; omega
  rw [valueAux_unfold _ _ _ (Finset.ne_empty_of_mem hm) (by
    have := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hm
    omega)]
  apply best_ne_win
  intro o ho
  obtain ⟨⟨x,hx⟩, _, rfl⟩ := List.mem_map.mp ho
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hx
  have catchx : 0 + x ≥ 2 - 1 := by omega
  simp only [Bool.false_eq_true, if_false, catchx, if_true]
  apply neg_ne_win
  rw [Replies.valueAux_shift_sub _ _ _ catchx false]
  intro loss
  by_cases first : x = 3
  · subst x
    have four : 4 ∈ (Finset.Icc 3 N).erase 3 := by simp; omega
    have win := Replies.loss_catch_pick loss four (by omega)
    have rest : ((Finset.Icc 3 N).erase 3).erase 4 = Finset.Icc 5 N := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [rest] at win
    exact tail N large even win
  · have prev : x - 1 ∈ (Finset.Icc 3 N).erase x := by
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    have win := Replies.loss_catch_pick loss prev (by omega)
    have zero : x - 1 - (0 + x - (2 - 1)) = 0 := by omega
    rw [zero] at win
    exact tied N large even x (by omega) hi win

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1
