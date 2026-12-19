import OMAReductions.R_CernyConjecture_cerny_conjecture_R3

/-!
# Reset bounds through a minimal invariant subset

A shortest path from a set of outside states to a closed component gives a
triangular entrance bound. Restrict the height to a smallest component and
apply the parent rank estimates to its own admissible maps.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2

open OMA.R_CernyConjecture_cerny_conjecture_R3

theorem closed_eval {α Q : Type*} (M : DFA α Q) (K : Finset Q)
    (closed : ∀ a x, x ∈ K → M.step x a ∈ K) (w : List α) {x : Q} (hx : x ∈ K) :
    M.evalFrom x w ∈ K := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (closed a x hx)

/-- Starting anywhere in B, a shortest path into K visits each state outside
both sets at most once. Its initial state accounts for the extra step. -/
theorem short_entry {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (K B : Finset Q) (outside : B ⊆ Kᶜ)
    (entry : ∃ (x : Q) (w : List α), x ∈ B ∧ M.evalFrom x w ∈ K) :
    ∃ (x : Q) (w : List α), x ∈ B ∧ M.evalFrom x w ∈ K ∧
      w.length ≤ Fintype.card Q - K.card - B.card + 1 := by
  classical
  let P (j : ℕ) := ∃ (x : Q) (w : List α), x ∈ B ∧ w.length = j ∧ M.evalFrom x w ∈ K
  have ex : ∃ j, P j := by
    obtain ⟨x,w,hx,hw⟩ := entry
    exact ⟨_,x,w,hx,rfl,hw⟩
  obtain ⟨x,w,hx,hl,hw⟩ := Nat.find_spec ex
  have shortest (y : Q) (hy : y ∈ B) (v : List α) (hv : M.evalFrom y v ∈ K) :
      w.length ≤ v.length := hl ▸ Nat.find_min' ex ⟨y,v,hy,rfl,hv⟩
  let p (i : ℕ) := M.evalFrom x (w.take i)
  have tail (i : ℕ) : M.evalFrom (p i) (w.drop i) ∈ K := by
    simpa [p, ← DFA.evalFrom_of_append] using hw
  have inside (i : ℕ) (hi : i < w.length) : p i ∈ insert x (Kᶜ \ B) := by
    by_cases e : i = 0
    · subst i; simp [p]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_sdiff.mpr
    constructor
    · apply Finset.mem_compl.mpr
      intro hit
      have hh := shortest x hx (w.take i) hit
      simp [List.length_take, hi.le] at hh
      omega
    · intro again
      have hh := shortest (p i) again (w.drop i) (tail i)
      simp only [List.length_drop] at hh
      omega
  have diff {i j : ℕ} (hij : i < j) (hj : j < w.length) : p i ≠ p j := by
    intro eq
    have hit : M.evalFrom x (w.take i ++ w.drop j) ∈ K := by
      rw [DFA.evalFrom_of_append]
      change M.evalFrom (p i) (w.drop j) ∈ K
      exact eq ▸ tail j
    have hh := shortest x hx _ hit
    simp only [List.length_append, List.length_take, min_eq_left (hij.trans hj).le,
      List.length_drop] at hh
    omega
  have inj : Set.InjOn p ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (diff h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (diff h (Finset.mem_range.mp hi) eq.symm).elim
  have count := Finset.card_le_card_of_injOn p (fun i hi => inside i (Finset.mem_range.mp hi)) inj
  have cap := Finset.card_insert_le x (Kᶜ \ B)
  rw [Finset.card_sdiff_of_subset outside, Finset.card_compl] at cap
  exact ⟨x,w,hx,hw,by simpa using count.trans cap⟩

/-- The cost to send every state into a nonempty invariant set is at most
choose(d+1,2), where d is the number of states outside the set. -/
theorem word_into_closed {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (sync : M.IsSynchronizing) (K : Finset Q) (hK : K.Nonempty)
    (closed : ∀ a x, x ∈ K → M.step x a ∈ K) :
    ∃ w : List α, (∀ x, M.evalFrom x w ∈ K) ∧
      w.length ≤ (Fintype.card Q - K.card + 1).choose 2 := by
  classical
  let d := Fintype.card Q - K.card
  obtain ⟨r,z,hr⟩ := sync
  obtain ⟨k,hk⟩ := hK
  have hz : z ∈ K := hr k ▸ closed_eval M K closed r hk
  have run (S : Finset Q) : ∃ w : List α, (∀ x ∈ S, M.evalFrom x w ∈ K) ∧
      w.length + (d - (S \ K).card + 1).choose 2 ≤ (d+1).choose 2 := by
    induction hsize : (S \ K).card using Nat.strong_induction_on generalizing S with
    | h size ih =>
      let B := S \ K
      have out : B ⊆ Kᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      have cap : B.card ≤ d := by simpa only [Finset.card_compl, d] using Finset.card_le_card out
      by_cases hb : B.Nonempty
      · obtain ⟨b,hb⟩ := hb
        obtain ⟨x,w,hx,hit,hl⟩ := short_entry M K B out ⟨b,r,hb,hr b ▸ hz⟩
        let g := fun y => M.evalFrom y w
        let T := S.image g
        have subset : T \ K ⊆ (B.erase x).image g := by
          intro y hy
          obtain ⟨hyT,hyK⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hyT
          have htK : t ∉ K := fun h => hyK (closed_eval M K closed w h)
          exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr
            ⟨fun e => hyK (e ▸ hit), Finset.mem_sdiff.mpr ⟨ht,htK⟩⟩,rfl⟩
        have lt : (T \ K).card < B.card :=
          ((Finset.card_le_card subset).trans Finset.card_image_le).trans_lt (Finset.card_erase_lt_of_mem hx)
        obtain ⟨v,hv,hvl⟩ := ih _ (show (T \ K).card < size from hsize ▸ lt) T rfl
        have hchoose := Nat.choose_le_choose 2 (show d-B.card+1+1 ≤ d-(T \ K).card+1 by omega)
        rw [Nat.choose_succ_succ' (d-B.card+1) 1, Nat.choose_one_right] at hchoose
        refine ⟨w ++ v, fun y hy => ?_, ?_⟩
        · rw [DFA.evalFrom_of_append]
          exact hv _ (Finset.mem_image_of_mem g hy)
        · change w.length ≤ d - B.card + 1 at hl
          simp only [List.length_append]
          change B.card = size at hsize
          rw [hsize] at hchoose hl
          norm_num only [Nat.reduceAdd] at hchoose
          omega
      · have small : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
        refine ⟨[], fun x hx => ?_, ?_⟩
        · by_contra h
          exact Finset.notMem_empty x (small ▸ (show x ∈ B from Finset.mem_sdiff.mpr ⟨hx,h⟩))
        · change B.card = size at hsize
          have he : size = 0 := by simpa [small] using hsize.symm
          simp [he]
  obtain ⟨w,hw,hlen⟩ := run Finset.univ
  exact ⟨w,fun x => hw x (Finset.mem_univ x), by dsimp [d] at hlen; omega⟩

theorem minimal_closed {Q : Type*} [Fintype Q] [Nonempty Q] (A : (Q → Q) → Prop) :
    ∃ K : Finset Q, K.Nonempty ∧ (∀ f, A f → ∀ x ∈ K, f x ∈ K) ∧
      ∀ L : Finset Q, L ⊆ K → L.Nonempty → (∀ f, A f → ∀ x ∈ L, f x ∈ L) → L = K := by
  classical
  let P (j : ℕ) := ∃ K : Finset Q, K.Nonempty ∧ (∀ f, A f → ∀ x ∈ K, f x ∈ K) ∧ K.card = j
  have ex : ∃ j, P j := ⟨_,Finset.univ,Finset.univ_nonempty,fun _ _ _ _ => Finset.mem_univ _,rfl⟩
  obtain ⟨K,hK,hcl,hlen⟩ := Nat.find_spec ex
  exact ⟨K,hK,hcl,fun L hsub hL hc => Finset.eq_of_subset_of_card_le hsub
    (hlen ▸ Nat.find_min' ex ⟨L,hL,hc,rfl⟩)⟩

/-- Restrict the height to an invariant component. Every ambient admissible
letter has an admissible restriction, so minimality survives saturation. -/
theorem restrict_height {Q : Type*} [Fintype Q] [DecidableEq Q] (h : Finset Q → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1) (mono : Monotone h)
    (down : ∀ S, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (K : Finset Q)
    (closed : ∀ f : Q → Q, (∀ T, h T ≤ h (T.image f) + 1) → ∀ x ∈ K, f x ∈ K)
    (minimal : ∀ L : Finset Q, L ⊆ K → L.Nonempty →
      (∀ f : Q → Q, (∀ T, h T ≤ h (T.image f) + 1) → ∀ x ∈ L, f x ∈ L) → L = K) :
    ∃ g : Finset K → ℕ, g Finset.univ = h K ∧
      (∀ S, g S = 0 ↔ S.card ≤ 1) ∧ Monotone g ∧
      (∀ S, 1 < S.card → ∃ f : K → K,
        (∀ T, g T ≤ g (T.image f) + 1) ∧ g (S.image f) < g S) ∧
      (∀ L : Finset K, L.Nonempty →
        (∀ f : K → K, (∀ T, g T ≤ g (T.image f) + 1) → ∀ x ∈ L, f x ∈ L) →
        L = Finset.univ) := by
  classical
  let e : K ↪ Q := Function.Embedding.subtype (fun x => x ∈ K)
  let g (S : Finset K) := h (S.map e)
  have top : Finset.univ.map e = K := by ext x; simp [e, Finset.mem_map]
  let lift (f : Q → Q) (hf : ∀ T, h T ≤ h (T.image f) + 1) (x : K) : K :=
    ⟨f x,closed f hf x x.property⟩
  have image (f : Q → Q) (hf : ∀ T, h T ≤ h (T.image f) + 1) (S : Finset K) :
      (S.image (lift f hf)).map e = (S.map e).image f := by
    simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def]
    rfl
  have admiss (f : Q → Q) (hf : ∀ T, h T ≤ h (T.image f) + 1) (T : Finset K) :
      g T ≤ g (T.image (lift f hf)) + 1 := by
    simpa only [g,image] using hf (T.map e)
  refine ⟨g,congrArg h top,fun S => ?_,fun _ _ incl => mono (Finset.map_subset_map.mpr incl),?_,?_⟩
  · simpa [g] using zero (S.map e)
  · intro S hs
    obtain ⟨f,hf,hlt⟩ := down (S.map e) (by simpa using hs)
    exact ⟨lift f hf,admiss f hf,by simpa only [g,image] using hlt⟩
  · intro L hL hcl
    have eq : L.map e = K := by
      apply minimal
      · intro x hx
        obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hx
        exact t.property
      · exact hL.map
      · intro f hf x hx
        obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨lift f hf t,hcl (lift f hf) (admiss f hf) t ht,rfl⟩
    exact Finset.map_injective e (eq.trans top.symm)

/-- The parent's low-rank estimates apply afresh after a restriction. The
new height may have admissible letters with no admissible ambient lift. -/
theorem rank_obstruction {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (h : Finset Q → ℕ) (hn : 7 ≤ Fintype.card Q) (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (bad : ¬ h Finset.univ ≤ (Fintype.card Q - 1)^2)
    (f : Q → Q) (hf : ∀ T, h T ≤ h (T.image f) + 1) :
    let r := (Finset.univ.image f).card
    5 ≤ r ∧ (Fintype.card Q-1)^2 + Fintype.card Q + 1 <
      2^(r-1) * (Fintype.card Q-r+3) := by
  classical
  let A := {g : Q → Q // ∀ T, h T ≤ h (T.image g) + 1}
  let M : DFA A Q := ⟨fun x a => a.val x,Classical.arbitrary Q,∅⟩
  have step (q : Q) (a : A) : M.step q a = a.val q := rfl
  obtain ⟨v,hv⟩ := canonical_word h M step down Finset.univ
  have sync : M.IsSynchronizing := ⟨v,sync_of_one M hv⟩
  have lower (w : List A) (hw : M.IsSynchronizingWord w) : h Finset.univ ≤ w.length := by
    obtain ⟨p,hp⟩ := hw
    have small : (Finset.univ.image (fun q => M.evalFrom q w)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
      exact (hp q).trans (hp s).symm
    simpa only [(zero _).2 small,Nat.zero_add] using canonical_bound h M step Finset.univ w
  let a : A := ⟨f,hf⟩
  let r := (Finset.univ.image f).card
  have rank : (Finset.univ.image (fun q => M.evalFrom q [a])).card = r := rfl
  have pos : 1 ≤ r := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem f (Finset.mem_univ M.start)⟩
  change 5 ≤ r ∧ _
  constructor
  · by_contra! low
    obtain ⟨w,hw,hl⟩ := cerny_of_rank_four M sync hn a (by rw [rank]; omega)
    exact bad ((lower w hw).trans hl)
  · by_contra! numeric
    obtain ⟨w,hw,hl⟩ := reset_length_of_rank M sync r pos
      (by simpa only [← Finset.card_univ] using (Finset.card_image_le (s := Finset.univ) (f := f)))
      [a] rank.le
    simp only [List.length_singleton] at hl
    change 2^(r-1) * (Fintype.card Q-r+3) ≤ (Fintype.card Q-1)^2 + Fintype.card Q + 1 at numeric
    rw [show 1+(Fintype.card Q-r)+2 = Fintype.card Q-r+3 by omega] at hl
    exact bad (by have := lower w hw; omega)

theorem triangle_le_square (d : ℕ) : (d+1).choose 2 ≤ d^2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.choose_succ_succ' (d+1) 1, Nat.choose_one_right]
    nlinarith

theorem combine_height (k d v : ℕ) (pos : 0 < k) (seven : 7 ≤ k+d)
    (one : k = 1 → v = 0) (few : k ≤ 5 → v < 2^k)
    (six : k = 6 → v ≤ 35) (large : 7 ≤ k → v ≤ (k-1)^2) :
    v + (d+1).choose 2 ≤ (k+d-1)^2 := by
  have t := triangle_le_square d
  rw [show k+d-1 = (k-1)+d by omega]
  by_cases big : 7 ≤ k
  · have hi := large big
    nlinarith [Nat.zero_le ((k-1)*d)]
  · interval_cases k <;> norm_num at * <;> nlinarith

/-- A six-state strongly connected height only needs the classical cubic
threshold at six, since the ambient problem has at least seven states. -/
def H1 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], Fintype.card Q = 6 →
    ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
    (∀ S, 1 < S.card → ∃ f : Q → Q,
      (∀ T, g T ≤ g (T.image f) + 1) ∧ g (S.image f) < g S) →
    (∀ L : Finset Q, L.Nonempty →
      (∀ f : Q → Q, (∀ T, g T ≤ g (T.image f) + 1) → ∀ x ∈ L, f x ∈ L) →
      L = Finset.univ) → g Finset.univ ≤ 35

/-- At larger sizes only systems without a proper nonempty invariant set
remain. The rank filter is imposed on the admissible maps of that system. -/
def H2 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
    ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
    (∀ S, g S < 2^(Fintype.card Q)) →
    (∀ S, 1 < S.card → ∃ f : Q → Q,
      (∀ T, g T ≤ g (T.image f) + 1) ∧ g (S.image f) < g S) →
    (∀ f : Q → Q, (∀ T, g T ≤ g (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (Fintype.card Q-1)^2 + Fintype.card Q + 1 <
        2^(r-1) * (Fintype.card Q-r+3)) →
    (∀ L : Finset Q, L.Nonempty →
      (∀ f : Q → Q, (∀ T, g T ≤ g (T.image f) + 1) → ∀ x ∈ L, f x ∈ L) →
      L = Finset.univ) → g Finset.univ ≤ (Fintype.card Q - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3.H2 := by
  intro small strong n hn h zero mono _ down _
  classical
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let admiss (f : Fin n → Fin n) := ∀ T, h T ≤ h (T.image f) + 1
  obtain ⟨K,hK,closed,minimal⟩ := minimal_closed admiss
  have : Nonempty K := hK.to_subtype
  obtain ⟨g,gtop,gzero,gmono,gdown,gstrong⟩ := restrict_height h zero mono down K closed minimal
  let A := {f : Fin n → Fin n // admiss f}
  let M : DFA A (Fin n) := ⟨fun x a => a.val x,⟨0,by omega⟩,∅⟩
  have step (q : Fin n) (a : A) : M.step q a = a.val q := rfl
  obtain ⟨r,hr⟩ := canonical_word h M step down Finset.univ
  have sync : M.IsSynchronizing := ⟨r,sync_of_one M hr⟩
  obtain ⟨w,hw,hl⟩ := word_into_closed M sync K hK (fun a => closed a.val a.property)
  have sub : Finset.univ.image (fun x => M.evalFrom x w) ⊆ K := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact hw x
  have first := canonical_bound h M step Finset.univ w
  have c : K.card ≤ n := by simpa using Finset.card_le_univ K
  have eq : K.card + (n-K.card) = n := by omega
  have coreBound : h K + (n-K.card+1).choose 2 ≤ (n-1)^2 := by
    apply le_trans ?_ (le_of_eq (congrArg (fun m : ℕ => (m-1)^2) eq))
    apply combine_height K.card (n-K.card) (h K) (Finset.card_pos.mpr hK) (by omega)
    · intro h1
      exact (zero K).2 h1.le
    · intro _
      simpa only [Fintype.card_coe,gtop] using height_range g gzero gdown Finset.univ
    · intro six
      have hs := small K (by simpa only [Fintype.card_coe] using six) g gzero gmono gdown gstrong
      simpa only [gtop] using hs
    · intro big
      have enough : 7 ≤ Fintype.card K := by simpa only [Fintype.card_coe] using big
      suffices hg : g Finset.univ ≤ (Fintype.card K - 1)^2 by
        simpa only [Fintype.card_coe,gtop] using hg
      by_contra bad
      exact bad (strong K enough g gzero gmono (height_range g gzero gdown) gdown
        (rank_obstruction g enough gzero gdown bad) gstrong)
  simp only [Fintype.card_fin] at hl
  exact first.trans ((Nat.add_le_add (mono sub) hl).trans coreBound)

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2
