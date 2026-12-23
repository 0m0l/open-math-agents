import OMAStatements.S_mo_339662
import Mathlib

/-!
# Optimal substring queries with one lie
Credit: @Oceanswave

Bounded queries realize every truth pattern. Updating the two survivor sets
matches the discrepancy count on each tree edge, giving both minimax theorems.
To build a short truthful decision tree, grow a known substring to the right
until neither extension occurs, then grow it to the left. Repeating queries
until two replies disagree protects the decision tree against a single lie.
The weight of fresh and spent candidates gives the matching counting bound.
-/
namespace OMA.SubstringGame
open OMA.S_mo_339662

lemma words_spec (q : Word) (l : ℕ) : q ∈ wordsThrough l ↔ q.length ≤ l := by
  induction l generalizing q with
  | zero => simp [wordsThrough]
  | succ l ih =>
    cases q with
    | nil => simp [wordsThrough]
    | cons a q => cases a <;> simp [wordsThrough,ih]

lemma representative {n : ℕ} (q : Word) :
    ∃ r ∈ queries n, ∀ k : Candidate n, truth r k = truth q k := by
  by_cases h : q.length ≤ longest n + 1
  · exact ⟨q,(words_spec _ _).2 h,fun _ => rfl⟩
  let r : Word := List.replicate (longest n + 1) false
  refine ⟨r,(words_spec _ _).2 (by simp [r]),?_⟩
  intro k
  have hk : (binary k).length ≤ longest n := Finset.le_sup (f := fun k : Candidate n => (binary k).length) (Finset.mem_univ k)
  have hr : ¬ r <:+: binary k := fun hi => by have := hi.length_le; simp [r] at this; omega
  have hq : ¬ q <:+: binary k := fun hi => by have := hi.length_le; omega
  simp [truth,hr,hq]

lemma normalizeQuery {n : ℕ} (S : State n) (q : Word) :
    ∃ r ∈ queries n, ∀ b, step S r b = step S q b := by
  obtain ⟨r,hr,he⟩ := representative (n := n) q
  exact ⟨r,hr,fun b => by simp [step,he]⟩

lemma accepted_step {n : ℕ} (mode : Bool) (S : State n) (q : Word)
    (b : Bool) (k : Candidate n) (e : ℕ) :
    accepted mode (step S q b) k e ↔
      accepted mode S k ((if truth q k = b then 0 else 1) + e) := by
  cases mode <;> by_cases h : truth q k = b <;>
    simp [accepted,possible,step,h]

lemma ask_spec {n : ℕ} (mode : Bool) (S : State n) (q : Word) (Y N : Tree n) :
    WinsBy mode S (.ask q Y N) ↔
      WinsBy mode (step S q true) Y ∧ WinsBy mode (step S q false) N := by
  constructor
  · intro h
    exact ⟨fun l a play k hk => h _ _ (Play.yes play) k ((accepted_step ..).mp hk),
      fun l a play k hk => h _ _ (Play.no play) k ((accepted_step ..).mp hk)⟩
  · rintro ⟨hy,hn⟩ l a play k hk
    cases play with
    | yes p => exact hy _ _ p k ((accepted_step ..).mpr hk)
    | no p => exact hn _ _ p k ((accepted_step ..).mpr hk)

lemma leaf_spec {n : ℕ} (mode : Bool) (S : State n) :
    (∃ a, WinsBy mode S (.leaf a)) ↔ (if mode then S.spent else viable S).card ≤ 1 := by
  have legal (k : Candidate n) : accepted mode S k 0 ↔ k ∈ (if mode then S.spent else viable S) := by
    cases mode <;> simp [accepted,possible,viable]
  constructor
  · rintro ⟨a,h⟩
    apply Finset.card_le_one_iff.2
    intro i j hi hj
    exact Option.some.inj ((h _ _ (.leaf _) i ((legal i).2 hi)).symm.trans
      (h _ _ (.leaf _) j ((legal j).2 hj)))
  · intro hc
    by_cases hex : (if mode then S.spent else viable S).Nonempty
    · obtain ⟨k,hk⟩ := hex
      refine ⟨some k,fun l a p j hj => ?_⟩
      cases p
      exact congrArg some (Finset.card_le_one_iff.mp hc hk ((legal j).mp hj))
    · refine ⟨none,fun l a p j hj => ?_⟩
      cases p
      exact (hex ⟨j,(legal j).mp hj⟩).elim

lemma win_spec {n : ℕ} (h : ℕ) (S : State n) :
    win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T := by
  induction h generalizing S with
  | zero =>
    simp only [win,decide_eq_true_eq]
    constructor
    · intro hc
      obtain ⟨a,ha⟩ := (leaf_spec false S).2 hc
      exact ⟨.leaf a,by simp [OMA.S_mo_339662.Tree.height],ha⟩
    · rintro ⟨T,ht,hwin⟩
      cases T with
      | leaf a => exact (leaf_spec false S).1 ⟨a,hwin⟩
      | ask q y z => simp [OMA.S_mo_339662.Tree.height] at ht
  | succ h ih =>
    simp only [win,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro (hc | ⟨q,hq,hy,hn⟩)
      · obtain ⟨a,ha⟩ := (leaf_spec false S).2 hc
        exact ⟨.leaf a,by simp [OMA.S_mo_339662.Tree.height],ha⟩
      · obtain ⟨Y,hY,hy'⟩ := (ih _).1 hy
        obtain ⟨N,hN,hn'⟩ := (ih _).1 hn
        exact ⟨.ask q Y N,by simp [OMA.S_mo_339662.Tree.height,hY,hN],(ask_spec false ..).2 ⟨hy',hn'⟩⟩
    · rintro ⟨T,ht,hw⟩
      cases T with
      | leaf a => exact Or.inl ((leaf_spec false S).1 ⟨a,hw⟩)
      | ask q Y N =>
        obtain ⟨r,hr,he⟩ := normalizeQuery S q
        obtain ⟨hy,hn⟩ := (ask_spec false ..).1 hw
        simp only [OMA.S_mo_339662.Tree.height,Nat.add_le_add_iff_right,max_le_iff] at ht
        exact Or.inr ⟨r,hr,he true ▸ (ih _).2 ⟨Y,ht.1,hy⟩,he false ▸ (ih _).2 ⟨N,ht.2,hn⟩⟩

lemma exact_spec {n : ℕ} (h : ℕ) (S : State n) :
    exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T := by
  induction h generalizing S with
  | zero =>
    simp only [exactWin,decide_eq_true_eq]
    constructor
    · intro hc
      obtain ⟨a,ha⟩ := (leaf_spec true S).2 hc
      exact ⟨.leaf a,trivial,ha⟩
    · rintro ⟨T,ht,hw⟩
      cases T with
      | leaf a => exact (leaf_spec true S).1 ⟨a,hw⟩
      | ask q Y N => exact ht.elim
  | succ h ih =>
    simp only [exactWin,decide_eq_true_eq]
    constructor
    · rintro ⟨q,hq,hy,hn⟩
      obtain ⟨Y,hY,hy'⟩ := (ih _).1 hy
      obtain ⟨N,hN,hn'⟩ := (ih _).1 hn
      exact ⟨.ask q Y N,⟨hY,hN⟩,(ask_spec true ..).2 ⟨hy',hn'⟩⟩
    · rintro ⟨T,ht,hw⟩
      cases T with
      | leaf a => exact ht.elim
      | ask q Y N =>
        obtain ⟨r,hr,he⟩ := normalizeQuery S q
        obtain ⟨hy,hn⟩ := (ask_spec true ..).1 hw
        exact ⟨r,hr,he true ▸ (ih _).2 ⟨Y,ht.1,hy⟩,he false ▸ (ih _).2 ⟨N,ht.2,hn⟩⟩


lemma child_subset {n : ℕ} (S : State n) (q : Word) (b : Bool) :
    viable (step S q b) ⊆ viable S := by
  intro k
  simp [viable,step]
  tauto

lemma trivial_win {n : ℕ} (h : ℕ) (S : State n) (hs : (viable S).card ≤ 1) : win h S = true := by
  cases h <;> simp [win,hs]

lemma trivial_exact {n : ℕ} (h : ℕ) (S : State n) (hs : (viable S).card ≤ 1) : exactWin h S = true := by
  induction h generalizing S with
  | zero =>
    simp only [exactWin,decide_eq_true_eq]
    exact (Finset.card_le_card (Finset.subset_union_right (s₁ := S.fresh) (s₂ := S.spent))).trans hs
  | succ h ih =>
    simp only [exactWin,decide_eq_true_eq]
    exact ⟨[],(words_spec _ _).2 (by simp),
      ih _ ((Finset.card_le_card (child_subset S [] true)).trans hs),
      ih _ ((Finset.card_le_card (child_subset S [] false)).trans hs)⟩

lemma pick {n : ℕ} (mode : Bool) (h : ℕ) (S : State n)
    (hex : ∃ q ∈ queries n, ∀ b, (if mode then @exactWin n else @win n) h (step S q b) = true) :
    ∃ q, winningQuestion mode h S = some q ∧ ∀ b, (if mode then @exactWin n else @win n) h (step S q b) = true := by
  let w := if mode then @exactWin n else @win n
  let qs := (queries n).filter (fun q => w h (step S q true) = true ∧ w h (step S q false) = true)
  obtain ⟨r,hr,hwin⟩ := hex
  have nonempty : qs.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,hwin true,hwin false⟩⟩
  refine ⟨qs.min' nonempty,?_,?_⟩
  · change (if hp : qs.Nonempty then some (qs.min' hp) else none) = _
    rw [dif_pos nonempty]
  · have hm := Finset.mem_filter.mp (Finset.min'_mem qs nonempty)
    intro b
    cases b
    · exact hm.2.2
    · exact hm.2.1

lemma sufficient_question {n : ℕ} (h : ℕ) (S : State n) (hs : 1 < (viable S).card)
    (hw : win (h+1) S = true) :
    ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true := by
  simp [win, Nat.not_le.mpr hs] at hw
  obtain ⟨q,hq,hy,hn⟩ := hw
  exact pick false h S ⟨q,hq,fun b => by cases b <;> assumption⟩

lemma exact_question {n : ℕ} (h : ℕ) (S : State n) (hw : exactWin (h+1) S = true) :
    ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true := by
  simp only [exactWin,decide_eq_true_eq] at hw
  obtain ⟨q,hq,hy,hn⟩ := hw
  exact pick true h S ⟨q,hq,fun b => by cases b <;> assumption⟩

lemma adversary {n : ℕ} (mode : Bool) (h : ℕ) (S : State n) (q : Word)
    (hw : (if mode then @exactWin n else @win n) (h+1) S = false) :
    let w := (if mode then @exactWin n else @win n)
    let C := step S q (!(w h (step S q true)))
    w h C = false ∧ 1 < (viable C).card := by
  obtain ⟨r,hr,he⟩ := normalizeQuery S q
  let w := (if mode then @exactWin n else @win n)
  have no : ¬ (w h (step S q true) = true ∧ w h (step S q false) = true) := by
    rintro ⟨hy,hn⟩
    rw [← he true] at hy
    rw [← he false] at hn
    cases mode <;> simp [w] at hy hn
    · simp [win,show ∃ z ∈ queries n, win h (step S z true) = true ∧ win h (step S z false) = true from ⟨r,hr,hy,hn⟩] at hw
    · simp [exactWin,show ∃ z ∈ queries n, exactWin h (step S z true) = true ∧ exactWin h (step S z false) = true from ⟨r,hr,hy,hn⟩] at hw
  have bad : w h (step S q (!(w h (step S q true)))) = false := by
    cases hy : w h (step S q true) <;> simp [hy] at no ⊢; assumption
  refine ⟨bad,lt_of_not_ge fun hc => ?_⟩
  cases mode <;> simp [w] at bad hc
  · rw [trivial_win _ _ hc] at bad; contradiction
  · rw [trivial_exact _ _ hc] at bad; contradiction

lemma layers {n : ℕ} {S : State n} (hd : Disjoint S.fresh S.spent) (q : Word) (b : Bool) :
    Disjoint (step S q b).fresh (step S q b).spent := by
  rw [Finset.disjoint_left] at hd ⊢
  intro k hk hk'
  simp only [step,Finset.mem_union,Finset.mem_filter] at hk hk'
  rcases hk' with h | h
  · exact hd hk.1 h.1
  · exact h.2 hk.2

lemma branch_count {n : ℕ} (S : State n) (q : Word) (h : ℕ) :
    let Y := step S q true
    let N := step S q false
    ((h+1)*Y.fresh.card + Y.spent.card) + ((h+1)*N.fresh.card + N.spent.card) =
    (h+2)*S.fresh.card + S.spent.card := by
  have d (b : Bool) : Disjoint (S.spent.filter (fun k => truth q k = b)) (S.fresh.filter (fun k => truth q k ≠ b)) := by
    rw [Finset.disjoint_left]; intro k hk hk'; exact (Finset.mem_filter.mp hk').2 (Finset.mem_filter.mp hk).2
  have part (s : Finset (Candidate n)) :
      (s.filter (fun k => truth q k = true)).card + (s.filter (fun k => truth q k = false)).card = s.card := by
    simpa using s.card_filter_add_card_filter_not (fun k => truth q k = true)
  dsimp only [step]
  rw [Finset.card_union_of_disjoint (d true),Finset.card_union_of_disjoint (d false)]
  simp only [Bool.not_eq_true,Bool.not_eq_false]
  nlinarith only [part S.fresh,part S.spent,congrArg (h * ·) (part S.fresh)]

lemma volume_bound {n : ℕ} (h : ℕ) (S : State n) (hd : Disjoint S.fresh S.spent)
    (hw : win h S = true) : (h+1)*S.fresh.card + S.spent.card ≤ 2^h := by
  have terminal (j : ℕ) (S : State n) (hd : Disjoint S.fresh S.spent) (hc : (viable S).card ≤ 1) :
      (j+1)*S.fresh.card + S.spent.card ≤ 2^j := by
    rw [viable,Finset.card_union_of_disjoint hd] at hc
    have H := Nat.lt_two_pow_self (n := j)
    by_cases hf : S.fresh.card = 0
    · simp [hf] at hc ⊢; omega
    · have h1 : S.fresh.card = 1 := by omega
      have h0 : S.spent.card = 0 := by omega
      simp [h1,h0]; omega
  induction h generalizing S with
  | zero => exact terminal 0 S hd (by simpa [win] using hw)
  | succ h ih =>
    by_cases hc : (viable S).card ≤ 1
    · exact terminal _ S hd hc
    simp [win,hc] at hw
    obtain ⟨q,_,hy,hn⟩ := hw
    have count := branch_count S q h
    dsimp only at count
    have Y := ih _ (layers hd q true) hy
    have N := ih _ (layers hd q false) hn
    rw [pow_succ]
    exact count ▸ (Nat.add_le_add Y N).trans_eq (by omega)


lemma spent_step {n : ℕ} (F : Finset (Candidate n)) (q : Word) (b : Bool) :
    step ⟨∅,F⟩ q b = ⟨∅, F.filter (fun k => truth q k = b)⟩ := by simp [step]

lemma twice_same {n : ℕ} (F : Finset (Candidate n)) (q : Word) (b : Bool) :
    step (step ⟨F,∅⟩ q b) q b = ⟨F.filter (fun k => truth q k = b),∅⟩ := by
  simp only [step,State.mk.injEq]
  constructor <;> ext k <;> simp

lemma twice_different {n : ℕ} (F : Finset (Candidate n)) (q : Word) (b : Bool) :
    step (step ⟨F,∅⟩ q b) q (!b) = ⟨∅,F⟩ := by
  cases b <;> simp only [step,State.mk.injEq] <;>
    constructor <;> ext k <;> cases H : truth q k <;> simp [H]

/-- Ask twice until the first disagreement. At that point the lie is spent,
so the original truthful tree answers the remainder, including the disputed query. -/
lemma protect {n : ℕ} (T : Tree n) (F : Finset (Candidate n)) (hT : Wins ⟨∅,F⟩ T) :
    ∃ U : Tree n, U.height ≤ 2*T.height+1 ∧ Wins ⟨F,∅⟩ U := by
  induction T generalizing F with
  | leaf a =>
    refine ⟨.leaf a,by simp [OMA.S_mo_339662.Tree.height],?_⟩
    intro l a' p k hk
    cases p
    exact hT _ _ (.leaf a) k (by simpa [possible,errors] using hk)
  | ask q Y N iy inn =>
    obtain ⟨hy,hn⟩ := (ask_spec false ..).1 hT
    rw [spent_step] at hy hn
    obtain ⟨Y',hY,hY'⟩ := iy _ hy
    obtain ⟨N',hN,hN'⟩ := inn _ hn
    let T : Tree n := .ask q Y N
    refine ⟨.ask q (.ask q Y' T) (.ask q T N'),?_,?_⟩
    · simp only [T,OMA.S_mo_339662.Tree.height] at *
      omega
    · apply (ask_spec false ..).2
      constructor <;> apply (ask_spec false ..).2
      · refine ⟨?_,?_⟩
        · rw [twice_same]; exact hY'
        · have e := twice_different F q true
          simp only [Bool.not_true] at e
          rw [e]; exact hT
      · refine ⟨?_,?_⟩
        · have e := twice_different F q false
          simp only [Bool.not_false] at e
          rw [e]; exact hT
        · rw [twice_same]; exact hN'


lemma binary_inj {n : ℕ} : Function.Injective (@binary n) := by
  have decode (m : ℕ) : m.bits.foldr Nat.bit 0 = m := by
    induction m using Nat.binaryRec' with
    | zero => simp
    | bit b k hk ih => simp [Nat.bits_append_bit k b hk,ih]
  intro i j he
  apply Fin.ext
  have h := congrArg (fun l : Word => l.reverse.foldr Nat.bit 0) he
  simpa [binary,decode] using h

lemma separates {n : ℕ} (i j : Candidate n) (ne : i ≠ j) :
    ∃ q : Word, truth q i ≠ truth q j := by
  by_contra! h
  have h₁ := h (binary i)
  have h₂ := h (binary j)
  have hi : binary i <:+: binary j := by simpa [truth] using h₁.symm
  have hj : binary j <:+: binary i := by simpa [truth] using h₂.symm
  exact ne (binary_inj (hi.eq_of_length_le hj.length_le))

lemma truthful_linear {n : ℕ} (F : Finset (Candidate n)) :
    ∃ T : Tree n, T.height ≤ F.card-1 ∧ Wins ⟨∅,F⟩ T := by
  classical
  induction ht : F.card using Nat.strong_induction_on generalizing F with
  | h t ih =>
    by_cases small : F.card ≤ 1
    · have hv : (viable (⟨∅,F⟩ : State n)).card ≤ 1 := by simpa [viable] using small
      obtain ⟨a,ha⟩ := (leaf_spec false _).2 hv
      exact ⟨.leaf a,Nat.zero_le _,ha⟩
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
    obtain ⟨q,hij⟩ := separates i j ne
    have shrink (b : Bool) : (F.filter (fun k => truth q k = b)).card < F.card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro eq
      have h₁ := (Finset.mem_filter.mp (eq.symm ▸ hi)).2
      have h₂ := (Finset.mem_filter.mp (eq.symm ▸ hj)).2
      exact hij (h₁.trans h₂.symm)
    obtain ⟨Y,hY,hy⟩ := ih _ (ht ▸ shrink true) _ rfl
    obtain ⟨N,hN,hn⟩ := ih _ (ht ▸ shrink false) _ rfl
    refine ⟨.ask q Y N,?_,(ask_spec false ..).2 ⟨?_,?_⟩⟩
    · simp only [OMA.S_mo_339662.Tree.height]
      have := shrink true
      have := shrink false
      omega
    · rw [spent_step]; exact hy
    · rw [spent_step]; exact hn

lemma linear_cap (n : ℕ) : win (3*(n-1)) (initial n) = true := by
  by_cases small : n ≤ 1
  · exact trivial_win _ _ (by simpa [initial,viable] using small)
  obtain ⟨T,hT,ht⟩ := truthful_linear (Finset.univ : Finset (Candidate n))
  obtain ⟨U,hU,hu⟩ := protect T _ ht
  exact (win_spec _ _).2 ⟨U,by simp [Candidate] at hT; omega,hu⟩


lemma final_word {n : ℕ} (F : Finset (Candidate n)) (q : Word)
    (hall : ∀ k ∈ F, q = binary k) :
    ∃ T : Tree n, T.height = 0 ∧ Wins ⟨∅,F⟩ T := by
  have hc : F.card ≤ 1 := Finset.card_le_one_iff.2 (fun hi hj => binary_inj ((hall _ hi).symm.trans (hall _ hj)))
  obtain ⟨a,ha⟩ := (leaf_spec false (⟨∅,F⟩ : State n)).2 (by simpa [viable] using hc)
  exact ⟨.leaf a,rfl,ha⟩

lemma maximal_infix {q w : Word} (hw : q <:+: w)
    (left : ∀ b : Bool, ¬ b::q <:+: w) (right : ∀ b : Bool, ¬ q++[b] <:+: w) : q = w := by
  obtain ⟨u,v,rfl⟩ := hw
  cases v with
  | cons b v => exact (right b ⟨u,v,by simp [List.append_assoc]⟩).elim
  | nil =>
    rcases u.eq_nil_or_concat' with rfl | ⟨u,b,rfl⟩
    · simp
    · exact (left b ⟨u,[],by simp [List.append_assoc]⟩).elim

/-- Test the two possible one-bit extensions. The third branch means both failed. -/
lemma extensions {n h : ℕ} (F : Finset (Candidate n)) (words : Bool → Word)
    (success : ∀ (b : Bool) (G : Finset (Candidate n)), G ⊆ F →
      (∀ k ∈ G, words b <:+: binary k) → ∃ T : Tree n, T.height ≤ h ∧ Wins ⟨∅,G⟩ T)
    (failure : ∀ G : Finset (Candidate n), G ⊆ F →
      (∀ k ∈ G, ∀ b, ¬ words b <:+: binary k) → ∃ T : Tree n, T.height ≤ h ∧ Wins ⟨∅,G⟩ T) :
    ∃ T : Tree n, T.height ≤ h+2 ∧ Wins ⟨∅,F⟩ T := by
  let F₀ := F.filter (fun k => truth (words false) k = true)
  let N₀ := F.filter (fun k => truth (words false) k = false)
  let F₁ := N₀.filter (fun k => truth (words true) k = true)
  let N₁ := N₀.filter (fun k => truth (words true) k = false)
  obtain ⟨Y,hY,hy⟩ := success false F₀ (Finset.filter_subset ..) (fun k hk => by
    simpa [truth] using (Finset.mem_filter.mp hk).2)
  obtain ⟨Z,hZ,hz⟩ := success true F₁ ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) (fun k hk => by
    simpa [truth] using (Finset.mem_filter.mp hk).2)
  obtain ⟨N,hN,hn⟩ := failure N₁ ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) (fun k hk b => by
    cases b
    · simpa [truth] using (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    · simpa [truth] using (Finset.mem_filter.mp hk).2)
  refine ⟨.ask (words false) Y (.ask (words true) Z N),by simp only [OMA.S_mo_339662.Tree.height]; omega,?_⟩
  apply (ask_spec false ..).2
  rw [spent_step,spent_step]
  refine ⟨hy,(ask_spec false ..).2 ?_⟩
  rw [spent_step,spent_step]
  exact ⟨hz,hn⟩

/-- Once no right extension occurs, reconstruct the rest on the left. -/
lemma grow_left {n : ℕ} (d : ℕ) (q : Word) (F : Finset (Candidate n))
    (hit : ∀ k ∈ F, q <:+: binary k) (length : ∀ k ∈ F, (binary k).length ≤ q.length + d)
    (stop : ∀ k ∈ F, ∀ b : Bool, ¬ q++[b] <:+: binary k) :
    ∃ T : Tree n, T.height ≤ 2*d ∧ Wins ⟨∅,F⟩ T := by
  induction d generalizing q F with
  | zero =>
    obtain ⟨T,ht,hT⟩ := final_word F q fun k hk => (hit k hk).eq_of_length_le (by simpa using length k hk)
    exact ⟨T,by omega,hT⟩
  | succ d ih =>
    rw [Nat.mul_succ]
    apply extensions F (fun b => b::q)
    · intro b G sub yes
      apply ih (b::q) G yes
      · intro k hk
        have := length k (sub hk)
        simp only [List.length_cons]
        omega
      · intro k hk a ha
        apply stop k (sub hk) a
        exact (show q++[a] <:+: (b::q)++[a] from ⟨[b],[],by simp⟩).trans ha
    · intro G sub no
      obtain ⟨T,ht,hT⟩ := final_word G q fun k hk => maximal_infix (hit k (sub hk)) (no k hk) (stop k (sub hk))
      exact ⟨T,by omega,hT⟩

lemma grow_right {n : ℕ} (d : ℕ) (q : Word) (F : Finset (Candidate n))
    (hit : ∀ k ∈ F, q <:+: binary k) (length : ∀ k ∈ F, (binary k).length ≤ q.length + d) :
    ∃ T : Tree n, T.height ≤ 2*d+2 ∧ Wins ⟨∅,F⟩ T := by
  induction d generalizing q F with
  | zero =>
    obtain ⟨T,ht,hT⟩ := final_word F q fun k hk => (hit k hk).eq_of_length_le (by simpa using length k hk)
    exact ⟨T,by omega,hT⟩
  | succ d ih =>
    apply extensions F (fun b => q++[b])
    · intro b G sub yes
      have len (k) (hk : k ∈ G) : (binary k).length ≤ (q++[b]).length+d := by
        have := length k (sub hk)
        simp only [List.length_append,List.length_singleton]
        omega
      obtain ⟨T,ht,hT⟩ := ih (q++[b]) G yes len
      exact ⟨T,by omega,hT⟩
    · intro G sub no
      exact grow_left (d+1) q G (fun k hk => hit k (sub hk)) (fun k hk => length k (sub hk)) no

lemma log_cap (n : ℕ) : win (4*n.log2+9) (initial n) = true := by
  have len (k : Candidate n) : (binary k).length ≤ n.log2+1 := by
    simp only [binary,List.length_reverse,Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    exact (show k.val+1 ≤ n by omega).trans_lt Nat.lt_log2_self
  obtain ⟨T,hT,ht⟩ := grow_right (n.log2+1) [] (Finset.univ : Finset (Candidate n))
    (by simp) (fun k _ => by simpa using len k)
  obtain ⟨U,hU,hu⟩ := protect T _ ht
  exact (win_spec _ _).2 ⟨U,by omega,hu⟩


lemma win_mono {n a b : ℕ} (S : State n) (hab : a ≤ b) (hw : win a S = true) : win b S = true := by
  obtain ⟨T,ht,hT⟩ := (win_spec _ _).1 hw
  exact (win_spec _ _).2 ⟨T,ht.trans hab,hT⟩

lemma exact_of_win {n : ℕ} (h : ℕ) (S : State n) (hw : win h S = true) : exactWin h S = true := by
  induction h generalizing S with
  | zero =>
    apply trivial_exact
    simpa [win] using hw
  | succ h ih =>
    by_cases hc : (viable S).card ≤ 1
    · exact trivial_exact _ _ hc
    simp [win,hc] at hw
    obtain ⟨q,hq,hy,hn⟩ := hw
    simp only [exactWin,decide_eq_true_eq]
    exact ⟨q,hq,ih _ hy,ih _ hn⟩

lemma least_in_range (cap : ℕ) (P : ℕ → Prop) [DecidablePred P] (hc : P cap) :
    let A := (Finset.range (cap+1)).filter P
    let best := if ha : A.Nonempty then A.min' ha else cap
    P best ∧ ∀ h, P h → best ≤ h := by
  let A := (Finset.range (cap+1)).filter P
  have mem : cap ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩
  have ne : A.Nonempty := ⟨cap,mem⟩
  dsimp only
  rw [dif_pos ne]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ ne)).2,?_⟩
  intro h hh
  by_cases small : h ≤ cap
  · exact A.min'_le h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩)
  · exact (A.min'_le cap mem).trans (by omega)

lemma opt_facts (n : ℕ) : win (optimal n) (initial n) = true ∧ ∀ h, win h (initial n) = true → optimal n ≤ h :=
  least_in_range (3*(n-1)) (fun h => win h (initial n) = true) (linear_cap n)

lemma exact_facts (n : ℕ) : 0 < exactOptimal n ∧ exactOptimal n ≤ 4*n.log2+9 ∧
    exactWin (exactOptimal n) (initial n) = true ∧
    ∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h := by
  have cap := exact_of_win _ _ (log_cap n)
  have h := least_in_range (4*n.log2+9) (fun j => 0 < j ∧ exactWin j (initial n) = true) ⟨by omega,cap⟩
  exact ⟨h.1.1,h.2 _ ⟨by omega,cap⟩,h.1.2,fun j hj hw => h.2 j ⟨hj,hw⟩⟩

lemma ask_win {n h : ℕ} {S : State n} (q : Word) (hq : q ∈ queries n)
    (hy : win h (step S q true) = true) (hn : win h (step S q false) = true) : win (h+1) S = true := by
  simp only [win,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inr ⟨q,hq,hy,hn⟩

lemma three_not_four : win 4 (initial 3) = false := by
  have obstruct : ∀ q ∈ queries 3, ∃ b : Bool,
      8 < 4*(step (initial 3) q b).fresh.card + (step (initial 3) q b).spent.card := by decide +kernel
  by_contra! hne
  have hw : win 4 (initial 3) = true := by simpa using hne
  have small : ¬ (viable (initial 3)).card ≤ 1 := by decide
  change (decide ((viable (initial 3)).card ≤ 1) || decide (∃ q ∈ queries 3,
    win 3 (step (initial 3) q true) = true ∧ win 3 (step (initial 3) q false) = true)) = true at hw
  rw [decide_eq_false small,Bool.false_or,decide_eq_true_eq] at hw
  obtain ⟨q,hq,hy,hn⟩ := hw
  obtain ⟨b,hb⟩ := obstruct q hq
  have hdis : Disjoint (initial 3).fresh (initial 3).spent := by simp [initial]
  cases b
  · exact (not_lt_of_ge (volume_bound 3 _ (layers hdis q false) hn)) hb
  · exact (not_lt_of_ge (volume_bound 3 _ (layers hdis q true) hy)) hb

lemma four_not_four : win 4 (initial 4) = false := by
  by_contra! hne
  have hw : win 4 (initial 4) = true := by simpa using hne
  have h := volume_bound 4 _ (show Disjoint (initial 4).fresh (initial 4).spent by simp [initial]) hw
  norm_num [initial,Candidate] at h

lemma exact_five {n : ℕ} (four : win 4 (initial n) = false) (five : win 5 (initial n) = true) :
    optimal n = 5 := by
  have h := opt_facts n
  have hu := h.2 _ five
  by_contra! ne
  have eq := win_mono (initial n) (show optimal n ≤ 4 by omega) h.1
  simp [four] at eq

lemma five_3 : win 5 (initial 3) = true := by
  apply ask_win [false] (by decide)
  · apply ask_win [] (by decide)
    · apply ask_win [false] (by decide)
      · exact trivial_win _ _ (by decide)
      · apply ask_win [false] (by decide)
        · exact trivial_win _ _ (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
    · exact trivial_win _ _ (by decide)
  · apply ask_win [false] (by decide)
    · apply ask_win [] (by decide)
      · apply ask_win [false] (by decide)
        · exact trivial_win _ _ (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
      · exact trivial_win _ _ (by decide)
    · apply ask_win [true, true] (by decide)
      · apply ask_win [true, true] (by decide)
        · exact trivial_win _ _ (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
      · apply ask_win [true, true] (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
        · exact trivial_win _ _ (by decide)

lemma five_4 : win 5 (initial 4) = true := by
  apply ask_win [false] (by decide)
  · apply ask_win [false] (by decide)
    · apply ask_win [false, false] (by decide)
      · apply ask_win [false, false] (by decide)
        · exact trivial_win _ _ (by decide)
        · apply ask_win [false, false] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
      · apply ask_win [false, false] (by decide)
        · apply ask_win [false, false] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
        · exact trivial_win _ _ (by decide)
    · apply ask_win [] (by decide)
      · apply ask_win [false] (by decide)
        · apply ask_win [false, false] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
      · exact trivial_win _ _ (by decide)
  · apply ask_win [false] (by decide)
    · apply ask_win [] (by decide)
      · apply ask_win [false] (by decide)
        · apply ask_win [false, false] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
      · exact trivial_win _ _ (by decide)
    · apply ask_win [true, true] (by decide)
      · apply ask_win [true, true] (by decide)
        · exact trivial_win _ _ (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
      · apply ask_win [true, true] (by decide)
        · apply ask_win [true, true] (by decide)
          · exact trivial_win _ _ (by decide)
          · exact trivial_win _ _ (by decide)
        · exact trivial_win _ _ (by decide)

end OMA.SubstringGame

open OMA.S_mo_339662 OMA.SubstringGame in
theorem OMA.solution : type_of% @OMA.S_mo_339662.main := by
  refine ⟨?_,?_,?_,exact_five three_not_four five_3,exact_five four_not_four five_4⟩
  · intro n h S
    exact ⟨win_spec _ _,sufficient_question _ _,fun q => adversary false h S q⟩
  · intro n h S
    exact ⟨exact_spec _ _,exact_question _ _,fun q => adversary true h S q⟩
  · intro n
    have h := opt_facts n
    refine ⟨fun j => ?_,?_,h.2 _ (log_cap n),exact_facts n⟩
    · rw [← win_spec]
      exact ⟨fun hj => win_mono _ hj h.1,h.2 j⟩
    · have hv := volume_bound (optimal n) _ (show Disjoint (initial n).fresh (initial n).spent by simp [initial]) h.1
      simpa [initial,Candidate] using hv
