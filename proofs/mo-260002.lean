import OMAStatements.S_mo_260002
import Mathlib
-- Credit: @pankajarm

namespace OMA.X321W3C

open OMA.S_mo_260002

lemma bp_succ (π : ℕ → Bool) (k : ℕ) :
    branchPrefix π (k + 1) = branchPrefix π k ++ [π k] := rfl

lemma bp_eq_map (π : ℕ → Bool) (n : ℕ) : branchPrefix π n = (List.range n).map π := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bp_succ, ih, List.range_succ, List.map_append]; rfl

lemma bp_length (π : ℕ → Bool) (n : ℕ) : (branchPrefix π n).length = n := by
  simp [bp_eq_map]

lemma bp_prefix (π : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    branchPrefix π m <+: branchPrefix π n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => rw [bp_succ]; exact ih.trans (List.prefix_append _ _)

/-- the branch following `v` and then `π` -/
def concatBr (v : List Bool) (π : ℕ → Bool) (i : ℕ) : Bool :=
  if i < v.length then v.getD i false else π (i - v.length)

lemma bp_concat (v : List Bool) (π : ℕ → Bool) (j : ℕ) :
    branchPrefix (concatBr v π) (v.length + j) = v ++ branchPrefix π j := by
  rw [bp_eq_map, bp_eq_map, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, concatBr]
    simp only [List.length_map, List.length_range] at h1
    rw [if_pos h1, List.getD_eq_getElem]
  · congr 1
    funext i
    simp [concatBr]

lemma branch_of_step (P : List Bool → Prop) (h0 : P []) (hs : ∀ v, P v → ∃ b, P (v ++ [b])) :
    ∃ π : ℕ → Bool, ∀ k, P (branchPrefix π k) := by
  classical
  let p : ℕ → {v // P v} := fun k => Nat.rec ⟨[], h0⟩
    (fun _ x => ⟨x.1 ++ [(hs x.1 x.2).choose], (hs x.1 x.2).choose_spec⟩) k
  have hp : ∀ k, branchPrefix (fun k => (hs (p k).1 (p k).2).choose) k = (p k).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [bp_succ, ih]
  exact ⟨fun k => (hs (p k).1 (p k).2).choose, fun k => by rw [hp]; exact (p k).2⟩

/-- generic run condition -/
def GRun {σ : Type} {m : ℕ} (init : σ → Bool) (delta : σ → Fin m → σ → σ → Bool)
    (t : InfTree m) (ρ : List Bool → σ) : Prop :=
  init (ρ []) = true ∧ ∀ w, delta (ρ w) (t w) (ρ (w ++ [false])) (ρ (w ++ [true])) = true

/-- generic acceptance condition -/
def GAcc {σ : Type} (acc : σ → Bool) (ρ : List Bool → σ) : Prop :=
  ∀ (π : ℕ → Bool) (k : ℕ), ∃ j, k ≤ j ∧ acc (ρ (branchPrefix π j)) = true

/-- an automaton with states in a finite type -/
noncomputable abbrev mkA (σ : Type) [Fintype σ] (m : ℕ) (init : σ → Bool)
    (delta : σ → Fin m → σ → σ → Bool) (acc : σ → Bool) : BuchiTreeAuto where
  numStates := Fintype.card σ
  numAlpha := m
  init i := init ((Fintype.equivFin σ).symm i)
  delta i a l r := delta ((Fintype.equivFin σ).symm i) a ((Fintype.equivFin σ).symm l)
    ((Fintype.equivFin σ).symm r)
  acc i := acc ((Fintype.equivFin σ).symm i)

lemma lang_mkA (σ : Type) [Fintype σ] (m : ℕ) (init : σ → Bool)
    (delta : σ → Fin m → σ → σ → Bool) (acc : σ → Bool) (t : InfTree m) :
    Lang (mkA σ m init delta acc) t ↔ ∃ ρ, GRun init delta t ρ ∧ GAcc acc ρ := by
  constructor
  · rintro ⟨ρ, ⟨h1, h2⟩, h3⟩
    exact ⟨fun w => (Fintype.equivFin σ).symm (ρ w), ⟨h1, h2⟩, h3⟩
  · rintro ⟨ρ, ⟨h1, h2⟩, h3⟩
    refine ⟨fun w => Fintype.equivFin σ (ρ w), ⟨?_, ?_⟩, ?_⟩
    · simpa [mkA] using h1
    · intro w; simpa [mkA] using h2 w
    · intro π k
      obtain ⟨j, hj, h⟩ := h3 π k
      exact ⟨j, hj, by simpa [mkA] using h⟩

lemma lang_iff (A : BuchiTreeAuto) (t : InfTree A.numAlpha) :
    Lang A t ↔ ∃ ρ, GRun A.init A.delta t ρ ∧ GAcc A.acc ρ := Iff.rfl

/-! ### deterministic runs -/

lemma detRun_eq_go (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) :
    detRun D t w = detRun.go D t [] D.q0 w := by
  cases w <;> rfl

lemma go_snoc (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) :
    ∀ (pref : List Bool) (q : Fin D.numStates) (b : Bool),
    detRun.go D t pref q (w ++ [b]) =
      (if b then (D.delta (detRun.go D t pref q w) (t (pref ++ w))).2
        else (D.delta (detRun.go D t pref q w) (t (pref ++ w))).1) := by
  induction w with
  | nil => intro pref q b; simp [detRun.go]
  | cons c rest ih =>
    intro pref q b
    simp only [List.cons_append, detRun.go]
    rw [ih]
    simp [List.append_assoc]

lemma detRun_snoc (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) (b : Bool) :
    detRun D t (w ++ [b]) =
      (if b then (D.delta (detRun D t w) (t w)).2 else (D.delta (detRun D t w) (t w)).1) := by
  rw [detRun_eq_go, detRun_eq_go, go_snoc]
  simp

lemma detRun_nil (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) : detRun D t [] = D.q0 := rfl

lemma detRun_congr (D : DetBuchiTreeAuto) (t t' : InfTree D.numAlpha) (w : List Bool)
    (h : ∀ u, u <+: w → u ≠ w → t u = t' u) : detRun D t w = detRun D t' w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [detRun_snoc, detRun_snoc, ih, h w (List.prefix_append _ _) (by simp)]
    intro u hu hne
    refine h u (hu.trans (List.prefix_append _ _)) ?_
    rintro rfl
    have := hu.length_le
    simp at this


/-! ### part 6 -/

/-- transitions of the existential automaton (false = seeking) -/
def dlt1 : Bool → Fin 2 → Bool → Bool → Bool
  | true, _, l, r => l && r
  | false, a, l, r => (!l && r) || (l && !r) || (decide (a.val = 1) && l && r)

lemma prefix_snoc_of_lt {v w : List Bool} (hv : v <+: w) (hne : v ≠ w) :
    ∃ b rest, w = v ++ b :: rest := by
  obtain ⟨r, rfl⟩ := hv
  cases r with
  | nil => simp at hne
  | cons b rest => exact ⟨b, rest, rfl⟩

lemma part6a : ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = 2,
    ∀ t : InfTree 2, Lang A (fun w => (t w).cast hA.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  classical
  refine ⟨mkA Bool 2 (fun s => !s) dlt1 (fun s => s), rfl, fun t => ?_⟩
  refine (lang_mkA Bool 2 (fun s => !s) dlt1 (fun s => s) t).trans ?_
  constructor
  · rintro ⟨ρ, ⟨hi, hd⟩, ha⟩
    by_contra hne
    push Not at hne
    obtain ⟨π, hπ⟩ := branch_of_step (fun v => ρ v = false) (by simpa using hi) (by
      intro v hv
      have h := hd v
      have hl : (t v).val ≠ 1 := hne v
      rw [show ρ v = false from hv] at h
      cases h1 : ρ (v ++ [false]) <;> cases h2 : ρ (v ++ [true])
      · exact ⟨false, h1⟩
      · exact ⟨false, h1⟩
      · exact ⟨true, h2⟩
      · rw [h1, h2] at h
        simp [dlt1, hl] at h)
    obtain ⟨j, -, hj⟩ := ha π 0
    rw [hπ j] at hj
    exact absurd hj (by simp)
  · rintro ⟨w, hw⟩
    refine ⟨fun v => !(decide (v <+: w)), ⟨by simp, fun v => ?_⟩, fun π k => ?_⟩
    · by_cases hv : v <+: w
      · by_cases hvw : v = w
        · subst hvw
          have h1 : ¬ (v ++ [false] <+: v) := fun h => by simpa using h.length_le
          have h2 : ¬ (v ++ [true] <+: v) := fun h => by simpa using h.length_le
          simp [h1, h2, dlt1, hw]
        · obtain ⟨b, rest, rfl⟩ := prefix_snoc_of_lt hv hvw
          cases b <;> simp [dlt1]
      · have h1 : ¬ (v ++ [false] <+: w) := fun h => hv ((List.prefix_append _ _).trans h)
        have h2 : ¬ (v ++ [true] <+: w) := fun h => hv ((List.prefix_append _ _).trans h)
        simp [hv, h1, h2, dlt1]
    · refine ⟨max k (w.length + 1), le_max_left _ _, ?_⟩
      have : ¬ (branchPrefix π (max k (w.length + 1)) <+: w) := by
        intro h
        have := h.length_le
        rw [bp_length] at this
        omega
      simp [this]

/-- the deterministic automaton for the all-zero trees -/
abbrev D0 : DetBuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  q0 := 1
  delta q a := if q = 1 ∧ a = 0 then (1, 1) else (0, 0)
  acc q := decide (q = 1)

lemma D0_delta_ne (q : Fin D0.numStates) (a : Fin D0.numAlpha) (h : ¬ (q = 1 ∧ a = 0)) :
    D0.delta q a = (0, 0) := if_neg h

lemma D0_delta_eq (a : Fin D0.numAlpha) (h : a = 0) : D0.delta 1 a = (1, 1) := if_pos ⟨rfl, h⟩

lemma part6b : ∃ D : DetBuchiTreeAuto, ∃ hD : D.numAlpha = 2,
    ∀ t : InfTree 2,
      DetLang D (fun w => (t w).cast hD.symm) ↔ ¬ ∃ w : List Bool, (t w).val = 1 := by
  refine ⟨D0, rfl, fun t => ?_⟩
  have ht : ∀ w, (t w).val = 1 ↔ t w ≠ 0 := by
    intro w
    constructor
    · intro h h0; rw [h0] at h; simp at h
    · intro h; have := (t w).2; have : (t w).val ≠ 0 := fun h' => h (Fin.ext h'); omega
  constructor
  · rintro hD ⟨w, hw⟩
    have hz : ∀ v, detRun D0 t (w ++ [false] ++ v) = 0 := by
      intro v
      induction v using List.reverseRecOn with
      | nil =>
        rw [List.append_nil, detRun_snoc, D0_delta_ne]
        · rfl
        · rintro ⟨-, h⟩; exact (ht w).1 hw h
      | append_singleton v b ih =>
        rw [← List.append_assoc, detRun_snoc, ih, D0_delta_ne]
        · cases b <;> rfl
        · rintro ⟨h, -⟩; exact absurd h (by decide)
    obtain ⟨j, hj, hacc⟩ := hD (concatBr (w ++ [false]) (fun _ => false)) (w ++ [false]).length
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [bp_concat] at hacc
    change decide (detRun D0 t _ = 1) = true at hacc
    rw [hz] at hacc
    simp at hacc
  · intro hno π k
    push Not at hno
    have h1 : ∀ v, detRun D0 t v = 1 := by
      intro v
      induction v using List.reverseRecOn with
      | nil => rfl
      | append_singleton v b ih =>
        rw [detRun_snoc, ih]
        have : t v = 0 := by
          by_contra h; exact hno v ((ht v).2 h)
        rw [D0_delta_eq _ this]
        cases b <;> rfl
    refine ⟨k, le_refl _, ?_⟩
    change decide (detRun D0 t _ = 1) = true
    rw [h1]; rfl

lemma part6c : ∀ (D : DetBuchiTreeAuto) (hD : D.numAlpha = 2),
    ¬ ∀ t : InfTree 2,
      DetLang D (fun w => (t w).cast hD.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  classical
  intro D hD hall
  have h0 := hall (fun _ => 0)
  have hn : ¬ DetLang D (fun w => ((fun _ => (0 : Fin 2)) w).cast hD.symm) := by
    rw [h0]; simp
  unfold DetLang at hn
  push Not at hn
  obtain ⟨π, k, hk⟩ := hn
  let v := branchPrefix π k ++ [!π k]
  let t1 : InfTree 2 := fun u => if u = v then 1 else 0
  have h1 := (hall t1).2 ⟨v, by simp [t1]⟩
  obtain ⟨j, hj, hacc⟩ := h1 π k
  have heq := detRun_congr D (fun w => (t1 w).cast hD.symm)
    (fun _ => (0 : Fin 2).cast hD.symm) (branchPrefix π j) ?_
  · rw [heq] at hacc
    exact hk j hj hacc
  · intro u hu _
    have hne : u ≠ v := by
      rintro rfl
      have hlen := hu.length_le
      simp only [v, List.length_append, bp_length, List.length_singleton] at hlen
      have h2 : branchPrefix π (k + 1) <+: branchPrefix π j := bp_prefix π (by omega)
      have h4 : branchPrefix π (k + 1) <+: v :=
        List.prefix_of_prefix_length_le h2 hu (by simp [v, bp_length])
      have h3 : branchPrefix π (k + 1) = v := h4.eq_of_length (by simp [v, bp_length])
      rw [bp_succ] at h3
      simp [v] at h3
    simp [t1, hne]


/-! ### part 3 : union -/

/-- union transitions -/
def dltU (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    Fin A1.numStates ⊕ Fin A2.numStates → Fin A1.numAlpha →
      Fin A1.numStates ⊕ Fin A2.numStates → Fin A1.numStates ⊕ Fin A2.numStates → Bool
  | .inl q, a, .inl l, .inl r => A1.delta q a l r
  | .inr q, a, .inr l, .inr r => A2.delta q (a.cast h) l r
  | _, _, _, _ => false

/-- union initial states -/
def initU (A1 A2 : BuchiTreeAuto) : Fin A1.numStates ⊕ Fin A2.numStates → Bool
  | .inl q => A1.init q
  | .inr q => A2.init q

/-- union accepting states -/
def accU (A1 A2 : BuchiTreeAuto) : Fin A1.numStates ⊕ Fin A2.numStates → Bool
  | .inl q => A1.acc q
  | .inr q => A2.acc q

lemma part3 : ∀ (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha),
      ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
        ∀ t : InfTree A1.numAlpha,
          Lang A (fun w => (t w).cast hA.symm) ↔
          Lang A1 t ∨ Lang A2 (fun w => (t w).cast h) := by
  intro A1 A2 h
  refine ⟨mkA (Fin A1.numStates ⊕ Fin A2.numStates) A1.numAlpha (initU A1 A2) (dltU A1 A2 h)
    (accU A1 A2), rfl, fun t => ?_⟩
  refine (lang_mkA _ _ _ _ _ t).trans ?_
  constructor
  · rintro ⟨ρ, ⟨hi, hd⟩, ha⟩
    cases h0 : ρ [] with
    | inl q0 =>
      have hall : ∀ w, ∃ q, ρ w = .inl q := by
        intro w
        induction w using List.reverseRecOn with
        | nil => exact ⟨q0, h0⟩
        | append_singleton w b ih =>
          obtain ⟨q, hq⟩ := ih
          have hdw := hd w
          rw [hq] at hdw
          cases hl : ρ (w ++ [false]) <;> cases hr : ρ (w ++ [true]) <;> rw [hl, hr] at hdw <;>
            simp only [dltU, Bool.false_eq_true] at hdw <;> cases b <;> simp [hl, hr]
      obtain ⟨ρ1, hρ1⟩ : ∃ ρ1 : List Bool → Fin A1.numStates, ∀ w, ρ w = .inl (ρ1 w) :=
        ⟨fun w => (hall w).choose, fun w => (hall w).choose_spec⟩
      simp only [GAcc, hρ1] at hi hd ha
      exact Or.inl ⟨ρ1, ⟨hi, hd⟩, ha⟩
    | inr q0 =>
      have hall : ∀ w, ∃ q, ρ w = .inr q := by
        intro w
        induction w using List.reverseRecOn with
        | nil => exact ⟨q0, h0⟩
        | append_singleton w b ih =>
          obtain ⟨q, hq⟩ := ih
          have hdw := hd w
          rw [hq] at hdw
          cases hl : ρ (w ++ [false]) <;> cases hr : ρ (w ++ [true]) <;> rw [hl, hr] at hdw <;>
            simp only [dltU, Bool.false_eq_true] at hdw <;> cases b <;> simp [hl, hr]
      obtain ⟨ρ2, hρ2⟩ : ∃ ρ2 : List Bool → Fin A2.numStates, ∀ w, ρ w = .inr (ρ2 w) :=
        ⟨fun w => (hall w).choose, fun w => (hall w).choose_spec⟩
      simp only [GAcc, hρ2] at hi hd ha
      exact Or.inr ⟨ρ2, ⟨hi, hd⟩, ha⟩
  · rintro (⟨ρ, ⟨hi, hd⟩, ha⟩ | ⟨ρ, ⟨hi, hd⟩, ha⟩)
    · exact ⟨fun w => .inl (ρ w), ⟨hi, hd⟩, ha⟩
    · exact ⟨fun w => .inr (ρ w), ⟨hi, hd⟩, ha⟩

/-! ### part 4 : intersection -/

lemma seq_fwd (a b f : ℕ → Bool) (hf : ∀ i, f (i + 1) = if f i then !b i else a i)
    (ha : ∀ k, ∃ j, k ≤ j ∧ a j = true) (hb : ∀ k, ∃ j, k ≤ j ∧ b j = true) :
    ∀ k, ∃ j, k ≤ j ∧ (!f j && a j) = true := by
  classical
  intro k
  have hm : ∃ m, k ≤ m ∧ f m = false := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj, hbj⟩ := hb k
    have h1 := hf j
    have h2 : f j = true := by simpa using hc j hj
    rw [h2, if_pos rfl, hbj] at h1
    exact hc (j + 1) (by omega) h1
  obtain ⟨m, hkm, hfm⟩ := hm
  have hex : ∃ j, m ≤ j ∧ a j = true := ha m
  have hj := Nat.find_spec hex
  have hmin : ∀ i, m ≤ i → i < Nat.find hex → a i = false := by
    intro i hi hij
    have := Nat.find_min hex hij
    simpa [hi] using this
  have hstay : ∀ i, m ≤ i → i ≤ Nat.find hex → f i = false := by
    intro i hi hij
    induction i, hi using Nat.le_induction with
    | base => exact hfm
    | succ i hmi ih =>
      rw [hf]
      simp [ih (by omega), hmin i hmi (by omega)]
  exact ⟨Nat.find hex, by omega, by simp [hstay _ hj.1 le_rfl, hj.2]⟩

lemma seq_bwd (a b f : ℕ → Bool) (hf : ∀ i, f (i + 1) = if f i then !b i else a i)
    (h : ∀ k, ∃ j, k ≤ j ∧ (!f j && a j) = true) :
    (∀ k, ∃ j, k ≤ j ∧ a j = true) ∧ (∀ k, ∃ j, k ≤ j ∧ b j = true) := by
  constructor
  · intro k
    obtain ⟨j, hj, h1⟩ := h k
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h1
    exact ⟨j, hj, h1.2⟩
  · intro k
    by_contra hc
    push Not at hc
    obtain ⟨j1, hj1, h1⟩ := h k
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h1
    have hf1 : f (j1 + 1) = true := by rw [hf, h1.1]; simpa using h1.2
    have hall : ∀ i, j1 + 1 ≤ i → f i = true := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hf1
      | succ i hmi ih =>
        rw [hf, ih]
        simpa using hc i (by omega)
    obtain ⟨j2, hj2, h2⟩ := h (j1 + 1)
    rw [hall j2 hj2] at h2
    simp at h2

/-- history-dependent fold along a word -/
def histF {α : Type} (g : α → List Bool → α) (a0 : α) (w : List Bool) : α :=
  if h : w = [] then a0 else g (histF g a0 w.dropLast) w.dropLast
termination_by w.length
decreasing_by
  have := List.length_pos_of_ne_nil h
  simp only [List.length_dropLast]
  omega

lemma histF_nil {α : Type} (g : α → List Bool → α) (a0 : α) : histF g a0 [] = a0 := by
  rw [histF]; simp

lemma histF_snoc {α : Type} (g : α → List Bool → α) (a0 : α) (w : List Bool) (b : Bool) :
    histF g a0 (w ++ [b]) = g (histF g a0 w) w := by
  rw [histF]; simp

/-- flag update -/
def nxt (A1 A2 : BuchiTreeAuto) (f : Bool) (q1 : Fin A1.numStates) (q2 : Fin A2.numStates) :
    Bool := if f then !(A2.acc q2) else A1.acc q1

/-- intersection initial states -/
def initI (A1 A2 : BuchiTreeAuto) (x : Fin A1.numStates × Fin A2.numStates × Bool) : Bool :=
  A1.init x.1 && A2.init x.2.1 && !x.2.2

/-- intersection transitions -/
def dltI (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha)
    (x : Fin A1.numStates × Fin A2.numStates × Bool) (a : Fin A1.numAlpha)
    (l r : Fin A1.numStates × Fin A2.numStates × Bool) : Bool :=
  A1.delta x.1 a l.1 r.1 && A2.delta x.2.1 (a.cast h) l.2.1 r.2.1 &&
    (l.2.2 == nxt A1 A2 x.2.2 x.1 x.2.1) && (r.2.2 == nxt A1 A2 x.2.2 x.1 x.2.1)

/-- intersection accepting states -/
def accI (A1 A2 : BuchiTreeAuto) (x : Fin A1.numStates × Fin A2.numStates × Bool) : Bool :=
  !x.2.2 && A1.acc x.1

lemma part4 : ∀ (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha),
      ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
        ∀ t : InfTree A1.numAlpha,
          Lang A (fun w => (t w).cast hA.symm) ↔
          Lang A1 t ∧ Lang A2 (fun w => (t w).cast h) := by
  intro A1 A2 h
  refine ⟨mkA (Fin A1.numStates × Fin A2.numStates × Bool) A1.numAlpha (initI A1 A2)
    (dltI A1 A2 h) (accI A1 A2), rfl, fun t => ?_⟩
  refine (lang_mkA _ _ _ _ _ t).trans ?_
  constructor
  · rintro ⟨ρ, ⟨hi, hd⟩, ha⟩
    simp only [initI, Bool.and_eq_true] at hi
    simp only [dltI, Bool.and_eq_true, beq_iff_eq] at hd
    have hb := fun π => seq_bwd (fun i => A1.acc (ρ (branchPrefix π i)).1)
      (fun i => A2.acc (ρ (branchPrefix π i)).2.1) (fun i => (ρ (branchPrefix π i)).2.2)
      (fun i => by
        simp only [bp_succ]
        cases π i
        · exact (hd _).1.2
        · exact (hd _).2) (fun k => ha π k)
    exact ⟨⟨fun w => (ρ w).1, ⟨hi.1.1, fun w => (hd w).1.1.1⟩, fun π => (hb π).1⟩,
      ⟨fun w => (ρ w).2.1, ⟨hi.1.2, fun w => (hd w).1.1.2⟩, fun π => (hb π).2⟩⟩
  · rintro ⟨⟨ρ1, ⟨hi1, hd1⟩, ha1⟩, ⟨ρ2, ⟨hi2, hd2⟩, ha2⟩⟩
    let F := histF (fun f w => nxt A1 A2 f (ρ1 w) (ρ2 w)) false
    refine ⟨fun w => (ρ1 w, ρ2 w, F w), ⟨?_, fun w => ?_⟩, fun π => ?_⟩
    · simp [initI, hi1, hi2, F, histF_nil]
    · simp only [dltI, hd1 w, hd2 w, F, histF_snoc]
      simp
    · exact seq_fwd (fun i => A1.acc (ρ1 (branchPrefix π i)))
        (fun i => A2.acc (ρ2 (branchPrefix π i))) (fun i => F (branchPrefix π i))
        (fun i => by simp only [bp_succ, F, histF_snoc]; rfl) (ha1 π) (ha2 π)

/-! ### part 5 : projection -/

lemma part5 : ∀ (A : BuchiTreeAuto) (m' : Nat) (f : Fin A.numAlpha → Fin m'),
      ∃ A' : BuchiTreeAuto, ∃ hA : A'.numAlpha = m',
        ∀ t' : InfTree m',
          Lang A' (fun w => (t' w).cast hA.symm) ↔
          ∃ t : InfTree A.numAlpha, (∀ w : List Bool, f (t w) = t' w) ∧ Lang A t := by
  classical
  intro A m' f
  refine ⟨mkA (Fin A.numStates × Fin A.numAlpha) m' (fun x => A.init x.1)
    (fun x a l r => decide (f x.2 = a) && A.delta x.1 x.2 l.1 r.1) (fun x => A.acc x.1),
    rfl, fun t' => ?_⟩
  refine (lang_mkA _ _ _ _ _ t').trans ?_
  constructor
  · rintro ⟨ρ, ⟨hi, hd⟩, ha⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    exact ⟨fun w => (ρ w).2, fun w => (hd w).1, fun w => (ρ w).1, ⟨hi, fun w => (hd w).2⟩, ha⟩
  · rintro ⟨t, ht, ρ, ⟨hi, hd⟩, ha⟩
    refine ⟨fun w => (ρ w, t w), ⟨hi, fun w => ?_⟩, ha⟩
    simp [ht w, hd w]


/-! ### part 2 : regular basis -/

instance finLenInst (D : ℕ) : Finite {u : List Bool // u.length ≤ D} :=
  (List.finite_length_le Bool D).to_subtype

lemma foldl_equiv {σ : Type} {k : ℕ} (e : σ ≃ Fin k) (step : σ → Bool → σ) (w : List Bool) :
    ∀ s : σ, w.foldl (fun i b => if b then e (step (e.symm i) true)
      else e (step (e.symm i) false)) (e s) = e (w.foldl step s) := by
  induction w with
  | nil => intro s; rfl
  | cons b rest ih =>
    intro s
    simp only [List.foldl_cons]
    rw [← ih]
    cases b <;> simp

lemma regular_of {m : ℕ} (σ : Type) [Finite σ] (s0 : σ) (step : σ → Bool → σ) (out : σ → Fin m)
    (t : InfTree m) (h : ∀ w, t w = out (w.foldl step s0)) : IsRegularTree t := by
  let e := Finite.equivFin σ
  refine ⟨Nat.card σ, e s0, fun i => e (step (e.symm i) false), fun i => e (step (e.symm i) true),
    fun i => out (e.symm i), fun w => ?_⟩
  have := foldl_equiv e step w s0
  rw [h w]
  convert (congrArg (fun i => out (e.symm i)) this).symm using 2
  simp

/-- the memory update of the regular tree -/
def stepM {n : ℕ} (ρ : List Bool → Fin n) (acc : Fin n → Bool) (rep : Fin n → List Bool) (D : ℕ)
    (m : Fin n × {u : List Bool // u.length ≤ D}) (b : Bool) :
    Fin n × {u : List Bool // u.length ≤ D} :=
  if h : acc (ρ (rep m.1 ++ m.2.1 ++ [b])) = true ∨ D ≤ m.2.1.length + 1 then
    (ρ (rep m.1 ++ m.2.1 ++ [b]), ⟨[], Nat.zero_le _⟩)
  else (m.1, ⟨m.2.1 ++ [b], by
    simp only [not_or, not_le] at h
    simp only [List.length_append, List.length_singleton]
    omega⟩)

lemma part2 (A : BuchiTreeAuto) :
    (∃ t : InfTree A.numAlpha, Lang A t) →
      ∃ t : InfTree A.numAlpha, Lang A t ∧ IsRegularTree t := by
  classical
  rintro ⟨t, ρ, ⟨hi, hd⟩, ha⟩
  have hsh : ∀ v π k, ∃ j, k ≤ j ∧ A.acc (ρ (v ++ branchPrefix π j)) = true := by
    intro v π k
    obtain ⟨j, hj, hacc⟩ := ha (concatBr v π) (v.length + k)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨k + j', by omega, ?_⟩
    rw [show v.length + k + j' = v.length + (k + j') by omega, bp_concat] at hacc
    exact hacc
  have hk : ∀ v, ∃ D, ∀ w : List Bool, w.length = D →
      ∃ u, u <+: w ∧ u ≠ [] ∧ A.acc (ρ (v ++ u)) = true := by
    intro v
    by_contra hc
    push Not at hc
    let Bad : List Bool → Prop := fun w => ∀ u, u <+: w → u ≠ [] → A.acc (ρ (v ++ u)) ≠ true
    let Ext : List Bool → Prop := fun u => ∀ D, ∃ w, Bad w ∧ u <+: w ∧ D ≤ w.length
    have e0 : Ext [] := fun D => by
      obtain ⟨w, hw, hb⟩ := hc D
      exact ⟨w, hb, List.nil_prefix, hw.ge⟩
    have es : ∀ u, Ext u → ∃ b, Ext (u ++ [b]) := by
      intro u hu
      by_contra hn
      push Not at hn
      have h0 := hn false
      have h1 := hn true
      simp only [Ext, not_forall, not_exists, not_and, not_le] at h0 h1
      obtain ⟨D0, hD0⟩ := h0
      obtain ⟨D1, hD1⟩ := h1
      obtain ⟨w, hwb, huw, hlen⟩ := hu (D0 + D1 + u.length + 1)
      obtain ⟨b, rest, rfl⟩ := prefix_snoc_of_lt huw (by rintro rfl; omega)
      have hp : u ++ [b] <+: u ++ b :: rest := ⟨rest, by simp⟩
      simp only [List.length_append, List.length_cons] at hlen
      cases b
      · have := hD0 _ hwb hp
        simp only [List.length_append, List.length_cons] at this
        omega
      · have := hD1 _ hwb hp
        simp only [List.length_append, List.length_cons] at this
        omega
    obtain ⟨π, hπ⟩ := branch_of_step Ext e0 es
    obtain ⟨j, hj, hacc⟩ := hsh v π 1
    obtain ⟨w, hwb, hpw, -⟩ := hπ j 0
    refine hwb (branchPrefix π j) hpw ?_ hacc
    intro h
    have := bp_length π j
    rw [h] at this
    simp at this
    omega
  let rep : Fin A.numStates → List Bool := fun q => if h : ∃ v, ρ v = q then h.choose else []
  have hrep : ∀ v, ρ (rep (ρ v)) = ρ v := by
    intro v
    have h : ∃ v', ρ v' = ρ v := ⟨v, rfl⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  let Dk : Fin A.numStates → ℕ := fun q => (hk (rep q)).choose
  let D := Finset.univ.sup Dk
  have hD : ∀ q, ∀ w : List Bool, D ≤ w.length →
      ∃ u, u <+: w ∧ u ≠ [] ∧ A.acc (ρ (rep q ++ u)) = true := by
    intro q w hw
    have hDq : Dk q ≤ D := Finset.le_sup (Finset.mem_univ q)
    obtain ⟨u, hu, hne, hacc⟩ := (hk (rep q)).choose_spec (w.take (Dk q))
      (by rw [List.length_take]; exact min_eq_left (le_trans hDq hw))
    exact ⟨u, hu.trans (List.take_prefix _ _), hne, hacc⟩
  let step := stepM ρ A.acc rep D
  let m0 : Fin A.numStates × {u : List Bool // u.length ≤ D} := (ρ [], ⟨[], Nat.zero_le _⟩)
  let M : List Bool → Fin A.numStates × {u : List Bool // u.length ≤ D} :=
    fun w => w.foldl step m0
  have hM : ∀ w b, M (w ++ [b]) = step (M w) b := by
    intro w b
    simp [M, List.foldl_append]
  let T : InfTree A.numAlpha := fun w => t (rep (M w).1 ++ (M w).2.1)
  let R : List Bool → Fin A.numStates := fun w => ρ (rep (M w).1 ++ (M w).2.1)
  have hR : ∀ w b, R (w ++ [b]) = ρ (rep (M w).1 ++ (M w).2.1 ++ [b]) := by
    intro w b
    simp only [R]
    rw [hM]
    simp only [step, stepM]
    split_ifs
    · simp only [List.append_nil]
      exact hrep _
    · simp [List.append_assoc]
  let Inv : Fin A.numStates × {u : List Bool // u.length ≤ D} → Prop :=
    fun m => ∀ u', u' <+: m.2.1 → u' ≠ [] → A.acc (ρ (rep m.1 ++ u')) ≠ true
  have hlt : ∀ m, Inv m → m.2.1.length < D := by
    intro m hm
    by_contra h
    push Not at h
    obtain ⟨u, hu, hne, hacc⟩ := hD m.1 m.2.1 h
    exact hm u hu hne hacc
  have key : ∀ m b, Inv m →
      (A.acc (ρ (rep m.1 ++ m.2.1 ++ [b])) = true ∧ (step m b).2.1 = []) ∨
      (Inv (step m b) ∧ (step m b).2.1.length = m.2.1.length + 1) := by
    intro m b hm
    by_cases hacc : A.acc (ρ (rep m.1 ++ m.2.1 ++ [b])) = true
    · left
      refine ⟨hacc, ?_⟩
      simp only [step, stepM]
      rw [dif_pos (Or.inl hacc)]
    · right
      by_cases hDl : D ≤ m.2.1.length + 1
      · exfalso
        obtain ⟨u, hu, hne, hacc'⟩ := hD m.1 (m.2.1 ++ [b]) (by simp; omega)
        rcases List.prefix_concat_iff.1 hu with rfl | hu'
        · rw [List.append_assoc] at hacc
          exact hacc hacc'
        · exact hm u hu' hne hacc'
      · have hst : step m b = (m.1, ⟨m.2.1 ++ [b], by simp; omega⟩) := by
          simp only [step, stepM]
          rw [dif_neg (by simp only [not_or]; exact ⟨hacc, hDl⟩)]
        rw [hst]
        refine ⟨?_, by simp⟩
        intro u' hu' hne
        rcases List.prefix_concat_iff.1 hu' with rfl | hu''
        · rw [← List.append_assoc]; exact hacc
        · exact hm u' hu'' hne
  have hInv : ∀ w, Inv (M w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro u' hu' hne
      exact absurd (List.prefix_nil.1 hu') hne
    | append_singleton w b ih =>
      rw [hM]
      rcases key (M w) b ih with ⟨-, h⟩ | ⟨h, -⟩
      · intro u' hu' hne
        rw [h] at hu'
        exact absurd (List.prefix_nil.1 hu') hne
      · exact h
  refine ⟨T, ⟨R, ⟨?_, fun w => ?_⟩, fun π k => ?_⟩, ?_⟩
  · show A.init (ρ (rep (ρ []) ++ [])) = true
    rw [List.append_nil, hrep]
    exact hi
  · show A.delta (R w) (T w) (R (w ++ [false])) (R (w ++ [true])) = true
    rw [hR, hR]
    exact hd _
  · by_contra hc
    push Not at hc
    have hgrow : ∀ i, i ≤ (M (branchPrefix π (k + i))).2.1.length := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        rw [show k + (i + 1) = (k + i) + 1 by omega, bp_succ, hM]
        rcases key (M (branchPrefix π (k + i))) (π (k + i)) (hInv _) with ⟨hacc, -⟩ | ⟨-, hlen⟩
        · exfalso
          apply hc (k + i + 1) (by omega)
          rw [bp_succ, hR]
          exact hacc
        · omega
    have h1 := hlt _ (hInv (branchPrefix π (k + D)))
    have h2 := hgrow D
    omega
  · exact regular_of (Fin A.numStates × {u : List Bool // u.length ≤ D}) m0 step
      (fun m => t (rep m.1 ++ m.2.1)) T (fun w => rfl)


lemma part1 : ∃ decideNonEmpty : BuchiTreeAuto → Bool,
    ∀ A : BuchiTreeAuto, decideNonEmpty A = true ↔ ∃ t : InfTree A.numAlpha, Lang A t := by
  classical
  exact ⟨fun A => decide (∃ t : InfTree A.numAlpha, Lang A t), fun A => decide_eq_true_iff⟩

end OMA.X321W3C

theorem OMA.solution : type_of% @OMA.S_mo_260002.main :=
  ⟨OMA.X321W3C.part1, OMA.X321W3C.part2, OMA.X321W3C.part3, OMA.X321W3C.part4,
    OMA.X321W3C.part5, OMA.X321W3C.part6a, OMA.X321W3C.part6b, OMA.X321W3C.part6c⟩
