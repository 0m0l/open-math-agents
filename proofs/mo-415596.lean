import OMAStatements.S_mo_415596
import Mathlib

namespace OMA_H_O
open FirstOrder OMA.S_mo_415596
universe u v w

def E {A : Type u} [Language.graph.Structure A] (a b : A) : Prop :=
  Language.Structure.RelMap Language.adj ![a, b]

lemma E_of {A : Type u} [Language.graph.Structure A] (f : Fin 2 → A) :
    Language.Structure.RelMap Language.adj f ↔ E (f 0) (f 1) := by
  have : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
  unfold E
  rw [← this]

def Sys {A B : Type u} [Language.graph.Structure A] [Language.graph.Structure B]
    (P : Set (A → B → Prop)) : Prop :=
  ∀ p ∈ P, (∀ x y x' y', p x y → p x' y' → ((x = x' ↔ y = y') ∧ (E x x' ↔ E y y'))) ∧
    (∀ x, ∃ y, ∃ q ∈ P, (∀ u v, p u v → q u v) ∧ q x y) ∧
    (∀ y, ∃ x, ∃ q ∈ P, (∀ u v, p u v → q u v) ∧ q x y)

def BF (A B : Type u) [Language.graph.Structure A] [Language.graph.Structure B] : Prop :=
  ∃ P : Set (A → B → Prop), P.Nonempty ∧ Sys P

lemma sys_sat {A B : Type u} [Language.graph.Structure A] [Language.graph.Structure B]
    {P : Set (A → B → Prop)} (hP : Sys P) {J : Type w} {idx : J → Type v} {n : ℕ}
    (φ : Form Language.graph idx n) : ∀ p ∈ P, ∀ (a : Fin n → A) (b : Fin n → B),
      (∀ i, p (a i) (b i)) → (φ.Sat a ↔ φ.Sat b) := by
  induction φ with
  | falsum => intro p _ a b _; exact Iff.rfl
  | equal s t =>
    intro p hp a b h
    cases s with
    | func f _ => exact isEmptyElim f
    | var i =>
      cases t with
      | func f _ => exact isEmptyElim f
      | var j => exact ((hP p hp).1 _ _ _ _ (h i) (h j)).1
  | rel R ts =>
    intro p hp a b h
    cases R
    have key : ∀ i, p ((ts i).realize a) ((ts i).realize b) := by
      intro i
      cases ts i with
      | func f _ => exact isEmptyElim f
      | var j => exact h j
    show Language.Structure.RelMap Language.adj (fun i => (ts i).realize a) ↔
      Language.Structure.RelMap Language.adj (fun i => (ts i).realize b)
    rw [E_of, E_of]
    exact ((hP p hp).1 _ _ _ _ (key 0) (key 1)).2
  | imp φ ψ h1 h2 =>
    intro p hp a b h
    exact imp_congr (h1 p hp a b h) (h2 p hp a b h)
  | all φ ih =>
    intro p hp a b h
    constructor
    · intro H y
      obtain ⟨x, q, hq, hpq, hxy⟩ := (hP p hp).2.2 y
      refine (ih q hq _ _ ?_).1 (H x)
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hxy
      · simpa using hpq _ _ (h i)
    · intro H x
      obtain ⟨y, q, hq, hpq, hxy⟩ := (hP p hp).2.1 x
      refine (ih q hq _ _ ?_).2 (H y)
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hxy
      · simpa using hpq _ _ (h i)
  | conj j φ ih =>
    intro p hp a b h
    exact forall_congr' fun i => ih i p hp a b h

lemma BF.elem {J : Type w} (idx : J → Type v) {A B : Str.{u}} (h : BF A B) :
    ElemEquiv idx A B := by
  obtain ⟨P, ⟨p, hp⟩, hP⟩ := h
  intro φ
  exact sys_sat hP φ p hp _ _ (fun i => i.elim0)

lemma iso_BF {A B : Type u} [Language.graph.Structure A] [Language.graph.Structure B]
    (e : A ≃[Language.graph] B) : BF A B := by
  refine ⟨{fun x y => y = e x}, ⟨_, rfl⟩, ?_⟩
  rintro p rfl
  refine ⟨?_, fun x => ⟨e x, _, rfl, fun _ _ h => h, rfl⟩,
    fun y => ⟨e.symm y, _, rfl, fun _ _ h => h, (e.apply_symm_apply y).symm⟩⟩
  rintro x y x' y' rfl rfl
  refine ⟨e.injective.eq_iff.symm, ?_⟩
  have := e.map_rel Language.adj ![x, x']
  exact this.symm.trans (E_of _)

def Cov {J : Type w} (idx : J → Type v) (T : Type u) : Prop :=
  ∃ (j : J) (f : idx j → Option T), Function.Surjective f

def Same {J : Type w} (idx : J → Type v) {A B : Type u} [Language.graph.Structure A]
    [Language.graph.Structure B] {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : Form Language.graph idx n, φ.Sat a ↔ φ.Sat b

lemma step {J : Type w} {idx : J → Type v} {A B : Type u} [Language.graph.Structure A]
    [Language.graph.Structure B] (hB : Cov idx B) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : Same idx a b) (x : A) :
    ∃ y : B, Same idx (Fin.snoc a x : Fin (n+1) → A) (Fin.snoc b y : Fin (n+1) → B) := by
  classical
  by_contra hn
  have h1 : ∀ y : B, ∃ φ : Form Language.graph idx (n+1),
      φ.Sat (Fin.snoc a x : Fin (n+1) → A) ∧ ¬ φ.Sat (Fin.snoc b y : Fin (n+1) → B) := by
    intro y
    have h2 : ¬ Same idx (Fin.snoc a x : Fin (n+1) → A) (Fin.snoc b y : Fin (n+1) → B) :=
      fun h => hn ⟨y, h⟩
    unfold Same at h2
    push Not at h2
    obtain ⟨φ, h3 | h3⟩ := h2
    · exact ⟨φ, h3⟩
    · exact ⟨.imp φ .falsum, fun h => h3.1 h, fun h => h h3.2⟩
  choose g hg1 hg2 using h1
  obtain ⟨j, f, hf⟩ := hB
  let G : Option B → Form Language.graph idx (n+1) := fun o =>
    match o with
    | none => .imp .falsum .falsum
    | some y => g y
  have hG : ∀ o, (G o).Sat (Fin.snoc a x : Fin (n+1) → A) := by
    intro o
    cases o with
    | none => exact fun h => h
    | some y => exact hg1 y
  have h4 := (h (.imp (.all (.imp (.conj j (fun i => G (f i))) .falsum)) .falsum)).1
    (fun H => H x (fun i => hG (f i)))
  apply h4
  intro y H
  obtain ⟨i, hi⟩ := hf (some y)
  have this : (G (f i)).Sat (Fin.snoc b y : Fin (n+1) → B) := H i
  rw [hi] at this
  exact hg2 y this

lemma elem_BF {J : Type w} {idx : J → Type v} {A B : Str.{u}} (hA : Cov idx A) (hB : Cov idx B)
    (h : ElemEquiv idx A B) : BF A B := by
  refine ⟨{p | ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B), Same idx a b ∧
    p = fun x y => ∃ i, a i = x ∧ b i = y}, ⟨_, 0, Fin.elim0, Fin.elim0, h, rfl⟩, ?_⟩
  rintro p ⟨n, a, b, hab, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x y x' y' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    refine ⟨hab (.equal (.var i) (.var j)), ?_⟩
    have := hab (.rel Language.adj ![.var i, .var j])
    exact (E_of _).symm.trans (this.trans (E_of _))
  · intro x
    obtain ⟨y, hy⟩ := step hB hab x
    refine ⟨y, _, ⟨_, _, _, hy, rfl⟩, ?_, Fin.last n, by simp, by simp⟩
    rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨i.castSucc, by simp, by simp⟩
  · intro y
    obtain ⟨x, hx⟩ := step hA (fun φ => (hab φ).symm) y
    refine ⟨x, _, ⟨_, _, _, fun φ => (hx φ).symm, rfl⟩, ?_, Fin.last n, by simp, by simp⟩
    rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨i.castSucc, by simp, by simp⟩

lemma cov_inf (T : Type u) : Cov infinity.{u} T := ⟨Option T, id, Function.surjective_id⟩

lemma cov_om (T : Type u) [Countable T] : Cov omegaOne T := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option T)
  exact ⟨(), f, hf⟩

/-! clubs -/
def Cl {M : Type u} (F : List M → M) (C : Set M) : Prop := ∀ l : List M, (∀ x ∈ l, x ∈ C) → F l ∈ C

def Clb {M : Type u} (Q : Set M → Prop) : Prop := ∃ F : List M → M, ∀ C, Cl F C → Q C

lemma clb_nat {M : Type u} {Q : ℕ → Set M → Prop} (h : ∀ n, Clb (Q n)) :
    Clb fun C => ∀ n, Q n C := by
  choose F hF using h
  refine ⟨fun l => F l.length.unpair.1 (l.take l.length.unpair.2), fun C hC n => hF n C ?_⟩
  intro l hl
  have h0 := hC [] (by simp)
  set x0 := F (([] : List M).length.unpair.1) (([] : List M).take ([] : List M).length.unpair.2)
  have hle : l.length ≤ Nat.pair n l.length := Nat.right_le_pair _ _
  have hlen : (l ++ List.replicate (Nat.pair n l.length - l.length) x0).length
      = Nat.pair n l.length := by simp; omega
  have := hC (l ++ List.replicate (Nat.pair n l.length - l.length) x0) (by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · rw [List.eq_of_mem_replicate hx]; exact h0)
  simp only [hlen, Nat.unpair_pair] at this
  simpa using this

lemma clb_and {M : Type u} {Q R : Set M → Prop} (h : Clb Q) (h' : Clb R) :
    Clb fun C => Q C ∧ R C := by
  obtain ⟨F, hF⟩ := clb_nat (Q := fun n => if n = 0 then Q else R) (by
    intro n; by_cases hn : n = 0 <;> simpa [hn])
  exact ⟨F, fun C hC => ⟨by simpa using hF C hC 0, by simpa using hF C hC 1⟩⟩

lemma clb_mono {M : Type u} {Q R : Set M → Prop} (h : Clb Q) (h' : ∀ C, Q C → R C) : Clb R := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun C hC => h' C (hF C hC)⟩

def DD {M : Type u} (F : List M → M) : ℕ → Set M
  | 0 => ∅
  | n+1 => DD F n ∪ Set.range (fun l : List (DD F n) => F (l.map Subtype.val))

lemma clb_ctbl {M : Type u} {Q : Set M → Prop} (h : Clb Q) : ∃ C : Set M, C.Countable ∧ Q C := by
  obtain ⟨F, hF⟩ := h
  let D : ℕ → Set M := DD F
  have hD : ∀ n, D (n+1) = D n ∪ Set.range (fun l : List (D n) => F (l.map (Subtype.val : D n → M))) :=
    fun n => rfl
  have hm : Monotone D := monotone_nat_of_le_succ fun n => by
    rw [hD]; exact Set.subset_union_left
  have hc : ∀ n, (D n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih =>
      rw [hD]
      haveI := ih.to_subtype
      exact ih.union (Set.countable_range _)
  refine ⟨⋃ n, D n, Set.countable_iUnion hc, hF _ ?_⟩
  intro l hl
  have : ∃ n, ∀ x ∈ l, x ∈ D n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.1 (hl a (by simp))
      refine ⟨max n m, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hm (le_max_right _ _) hm'
      · exact hm (le_max_left _ _) (hn x hx)
  obtain ⟨n, hn⟩ := this
  refine Set.mem_iUnion.2 ⟨n+1, ?_⟩
  rw [hD]
  refine Or.inr ⟨l.pmap (fun x hx => ⟨x, hx⟩) hn, ?_⟩
  simp [List.map_pmap]

instance subI (S : SimLang) {M : Type u} [S.L.Structure M] (C : Set M) : S.L.Structure C where
  funMap := fun {n} f _ => ((S.relational n).false f).elim
  RelMap := fun r a => Language.Structure.RelMap r (fun i => (a i : M))

lemma term_sub (S : SimLang) {M : Type u} [S.L.Structure M] (C : Set M) {n : ℕ}
    (t : S.L.Term (Fin n)) (a : Fin n → C) :
    ((t.realize a : C) : M) = t.realize (fun i => (a i : M)) := by
  cases t with
  | var i => rfl
  | func f _ => exact ((S.relational _).false f).elim

lemma snoc_sub {M : Type u} (C : Set M) {n : ℕ} (a : Fin n → C) (x : C) :
    (fun i => ((Fin.snoc a x : Fin (n+1) → C) i : M)) =
      (Fin.snoc (fun i => (a i : M)) (x : M) : Fin (n+1) → M) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

lemma sat_clb (S : SimLang) {M : Type u} [S.L.Structure M] [Nonempty M] {n : ℕ}
    (φ : Form S.L omegaOne n) :
    Clb fun C : Set M => ∀ a : Fin n → C, φ.Sat a ↔ φ.Sat (fun i => (a i : M)) := by
  classical
  obtain ⟨m0⟩ := ‹Nonempty M›
  induction φ with
  | falsum => exact ⟨fun _ => m0, fun C _ a => Iff.rfl⟩
  | equal s t =>
    refine ⟨fun _ => m0, fun C _ a => ?_⟩
    show s.realize a = t.realize a ↔ s.realize _ = t.realize _
    rw [← term_sub, ← term_sub, Subtype.ext_iff]
  | rel R ts =>
    refine ⟨fun _ => m0, fun C _ a => ?_⟩
    show Language.Structure.RelMap R (fun i => (((ts i).realize a : C) : M)) ↔
      Language.Structure.RelMap R (fun i => (ts i).realize _)
    simp only [term_sub]
  | imp φ ψ h1 h2 =>
    exact clb_mono (clb_and h1 h2) fun C h a => imp_congr (h.1 a) (h.2 a)
  | conj j φ ih =>
    exact clb_mono (clb_nat ih) fun C h a => forall_congr' fun i => h i a
  | @all n φ ih =>
    have hw : ∀ a : Fin n → M, ∃ x : M, (¬ ∀ x, φ.Sat (Fin.snoc a x : Fin (n+1) → M)) →
        ¬ φ.Sat (Fin.snoc a x : Fin (n+1) → M) := by
      intro a
      by_cases h : ∀ x, φ.Sat (Fin.snoc a x : Fin (n+1) → M)
      · exact ⟨m0, fun h' => (h' h).elim⟩
      · obtain ⟨x, hx⟩ := not_forall.1 h
        exact ⟨x, fun _ => hx⟩
    choose W hW using hw
    have h2 : Clb fun C : Set M => ∀ a : Fin n → C, W (fun i => (a i : M)) ∈ C := by
      refine ⟨fun l => W (fun i => l.getD i m0), fun C hC a => ?_⟩
      have := hC (List.ofFn (fun i => (a i : M))) (by
        intro x hx
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact (a i).2)
      simpa using this
    refine clb_mono (clb_and ih h2) fun C h a => ?_
    constructor
    · intro H
      by_contra hn
      have h3 := hW _ hn
      have h4 := (h.1 _).1 (H ⟨_, h.2 a⟩)
      rw [snoc_sub] at h4
      exact h3 h4
    · intro H x
      refine (h.1 _).2 ?_
      rw [snoc_sub]
      exact H x

lemma E_part (S : SimLang) (U : S.L.Relations 1) {M : Type u} [S.L.Structure M]
    (x y : part S U M) : E x y ↔
      Language.Structure.RelMap (S.inc.onRelation Language.adj) ![(x.1 : M), (y.1 : M)] := by
  have : (fun i => ((![x, y] i : part S U M).1 : M)) = ![(x.1 : M), (y.1 : M)] := by
    funext i; fin_cases i <;> rfl
  rw [← this]; exact Iff.rfl

lemma rel_sub2 (S : SimLang) {M : Type u} [S.L.Structure M] (C : Set M) (r : S.L.Relations 2)
    (x y : C) : Language.Structure.RelMap r ![x, y] ↔
      Language.Structure.RelMap r ![(x : M), (y : M)] := by
  have : (fun i => ((![x, y] i : C) : M)) = ![(x : M), (y : M)] := by
    funext i; fin_cases i <;> rfl
  rw [← this]; exact Iff.rfl

lemma car_sub (S : SimLang) {M : Type u} [S.L.Structure M] (C : Set M) (U : S.L.Relations 1)
    (x : C) : x ∈ carrier S U C ↔ (x : M) ∈ carrier S U M := by
  have : (fun i => ((![x] i : C) : M)) = ![(x : M)] := by
    funext i; fin_cases i; rfl
  show _ ↔ Language.Structure.RelMap U ![(x : M)]
  rw [← this]; exact Iff.rfl

inductive Lose {A B : Type u} [Language.graph.Structure A] [Language.graph.Structure B] :
    List (A × B) → Prop
  | bad (l) : ¬ (∀ z ∈ l, ∀ w ∈ l, ((z.1 = w.1 ↔ z.2 = w.2) ∧ (E z.1 w.1 ↔ E z.2 w.2))) → Lose l
  | fo (l) (a : A) : (∀ b, Lose ((a, b) :: l)) → Lose l
  | ba (l) (b : B) : (∀ a, Lose ((a, b) :: l)) → Lose l

lemma lose_BF {A B : Type u} [Language.graph.Structure A] [Language.graph.Structure B]
    (h : ¬ Lose ([] : List (A × B))) : BF A B := by
  refine ⟨{p | ∃ l : List (A × B), ¬ Lose l ∧ p = fun x y => (x, y) ∈ l}, ⟨_, _, h, rfl⟩, ?_⟩
  rintro p ⟨l, hl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y x' y' h1 h2
    by_contra hn
    exact hl (.bad l fun H => hn (H _ h1 _ h2))
  · intro x
    by_contra hn
    refine hl (.fo l x fun b => ?_)
    by_contra hb
    exact hn ⟨b, _, ⟨_, hb, rfl⟩, fun _ _ h => List.mem_cons_of_mem _ h, by simp⟩
  · intro x
    by_contra hn
    refine hl (.ba l x fun b => ?_)
    by_contra hb
    exact hn ⟨b, _, ⟨_, hb, rfl⟩, fun _ _ h => List.mem_cons_of_mem _ h, by simp⟩

lemma lose_clb (S : SimLang) {M : Type u} [S.L.Structure M] (m0 : M)
    {l : List (part S S.X M × part S S.Y M)} (h : Lose l) :
    Clb fun C : Set M => ∀ P : Set (part S S.X C → part S S.Y C → Prop), Sys P → ∀ p ∈ P,
      ¬ ∀ z ∈ l, ∃ x y, p x y ∧ (x.1.1 : M) = z.1.1 ∧ (y.1.1 : M) = z.2.1 := by
  classical
  induction h with
  | bad l h =>
    refine ⟨fun _ => m0, fun C _ P hP p hp H => h ?_⟩
    intro z hz w hw
    obtain ⟨x, y, h1, h2, h3⟩ := H z hz
    obtain ⟨x', y', h1', h2', h3'⟩ := H w hw
    have := (hP p hp).1 _ _ _ _ h1 h1'
    rw [E_part, E_part, rel_sub2, rel_sub2, h2, h2', h3, h3'] at this
    rw [E_part, E_part]
    refine ⟨?_, this.2⟩
    have e1 : x = x' ↔ z.1 = w.1 := by
      constructor
      · rintro rfl; exact Subtype.ext (h2.symm.trans h2')
      · intro h; exact Subtype.ext (Subtype.ext (by rw [h2, h2', h]))
    have e2 : y = y' ↔ z.2 = w.2 := by
      constructor
      · rintro rfl; exact Subtype.ext (h3.symm.trans h3')
      · intro h; exact Subtype.ext (Subtype.ext (by rw [h3, h3', h]))
    rw [← e1, ← e2]; exact this.1
  | fo l a _ ih =>
    choose F hF using ih
    refine ⟨fun l => match l with
      | [] => a.1
      | b :: r => if h : b ∈ carrier S S.Y M then F ⟨b, h⟩ r else m0, fun C hC P hP p hp H => ?_⟩
    have ha : a.1 ∈ C := hC [] (by simp)
    obtain ⟨y, q, hq, hpq, hxy⟩ := (hP p hp).2.1 ⟨⟨a.1, ha⟩, (car_sub S C S.X _).2 a.2⟩
    have hy : (y.1.1 : M) ∈ carrier S S.Y M := (car_sub S C S.Y _).1 y.2
    refine hF ⟨y.1.1, hy⟩ C ?_ P hP q hq ?_
    · intro r hr
      have := hC (y.1.1 :: r) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact y.1.2
        · exact hr x hx)
      simpa only [dif_pos hy] using this
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨_, _, hxy, rfl, rfl⟩
      · obtain ⟨x, y, h1, h2⟩ := H z hz
        exact ⟨x, y, hpq _ _ h1, h2⟩
  | ba l a _ ih =>
    choose F hF using ih
    refine ⟨fun l => match l with
      | [] => a.1
      | b :: r => if h : b ∈ carrier S S.X M then F ⟨b, h⟩ r else m0, fun C hC P hP p hp H => ?_⟩
    have ha : a.1 ∈ C := hC [] (by simp)
    obtain ⟨y, q, hq, hpq, hxy⟩ := (hP p hp).2.2 ⟨⟨a.1, ha⟩, (car_sub S C S.Y _).2 a.2⟩
    have hy : (y.1.1 : M) ∈ carrier S S.X M := (car_sub S C S.X _).1 y.2
    refine hF ⟨y.1.1, hy⟩ C ?_ P hP q hq ?_
    · intro r hr
      have := hC (y.1.1 :: r) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact y.1.2
        · exact hr x hx)
      simpa only [dif_pos hy] using this
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨_, _, hxy, rfl, rfl⟩
      · obtain ⟨x, y, h1, h2⟩ := H z hz
        exact ⟨x, y, hpq _ _ h1, h2⟩

lemma key (S : SimLang) (φ : Form S.L omegaOne 0) (h : IsSimilarityNotion.{u} S φ)
    {A B : Str.{u}} (hs : Similar S φ A B) : ElemEquiv infinity.{u} A B := by
  obtain ⟨M, str, hM, ⟨ea⟩, ⟨eb⟩⟩ := hs
  have hb : BF (part S S.X M) (part S S.Y M) := by
    by_cases hne : Nonempty M
    · by_contra hn
      have hl : Lose ([] : List (part S S.X M × part S S.Y M)) := by
        by_contra h; exact hn (lose_BF h)
      obtain ⟨C, hc, h1, h2⟩ := clb_ctbl (clb_and (sat_clb S (M := M) φ)
        (lose_clb S hne.some hl))
      haveI := hc.to_subtype
      have h3 : φ.True C := by
        refine (h1 _).2 ?_
        have e : (fun i => ((Fin.elim0 i : C) : M)) = (Fin.elim0 : Fin 0 → M) :=
          funext fun i => i.elim0
        rw [e]; exact hM
      have h4 := h (part S S.X C) (part S S.Y C)
        ⟨C, _, h3, ⟨Language.Equiv.refl _ _⟩, ⟨Language.Equiv.refl _ _⟩⟩
      haveI : Countable (part S S.X C) := inferInstanceAs (Countable (carrier S S.X C))
      haveI : Countable (part S S.Y C) := inferInstanceAs (Countable (carrier S S.Y C))
      obtain ⟨P, ⟨p, hp⟩, hP⟩ := elem_BF (cov_om _) (cov_om _) h4
      exact h2 P hP p hp (by simp)
    · refine ⟨{fun _ _ => False}, ⟨_, rfl⟩, ?_⟩
      rintro p rfl
      exact ⟨fun _ _ _ _ h => h.elim, fun x => (hne ⟨x.1⟩).elim, fun x => (hne ⟨x.1⟩).elim⟩
  intro ψ
  exact ((BF.elem infinity.{u} (iso_BF ea) ψ).symm.trans (BF.elem _ hb ψ)).trans
    (BF.elem _ (iso_BF eb) ψ)

/-! the similarity notion -/
inductive R4 : ℕ → Type
  | e : R4 2
  | x : R4 1
  | y : R4 1
  | r : R4 3

def L4 : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, R4⟩

def S4 : SimLang where
  L := L4
  relational := fun _ => inferInstanceAs (IsEmpty Empty)
  finite := by
    refine Finite.of_surjective
      (fun i : Fin 4 => (![⟨2, R4.e⟩, ⟨1, R4.x⟩, ⟨1, R4.y⟩, ⟨3, R4.r⟩] i : Σ n, R4 n)) ?_
    rintro ⟨n, r⟩
    cases r
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  inc := ⟨fun _ f => isEmptyElim f, fun _ r => match r with | .adj => R4.e⟩
  inc_injective := ⟨fun {n} f => isEmptyElim f, fun {n} a b _ => by cases a; cases b; rfl⟩
  X := R4.x
  Y := R4.y
  X_ne_Y := by intro h; cases h

abbrev Fm := Form L4 omegaOne
def nt {n} (φ : Fm n) : Fm n := .imp φ .falsum
def ex {n} (φ : Fm (n+1)) : Fm n := nt (.all (nt φ))
def an {n} (φ ψ : Fm n) : Fm n := nt (.imp φ (nt ψ))
def fe {n} (i j : Fin n) : Fm n := .rel R4.e ![.var i, .var j]
def fx {n} (i : Fin n) : Fm n := .rel R4.x ![.var i]
def fy {n} (i : Fin n) : Fm n := .rel R4.y ![.var i]
def fr {n} (i j k : Fin n) : Fm n := .rel R4.r ![.var i, .var j, .var k]
def fq {n} (i j : Fin n) : Fm n := .equal (.var i) (.var j)

section
variable {M : Type u} [L4.Structure M]
def Me (a b : M) : Prop := Language.Structure.RelMap (L := L4) (M := M) (n := 2) R4.e ![a, b]
def Mx (a : M) : Prop := Language.Structure.RelMap (L := L4) (M := M) (n := 1) R4.x ![a]
def My (a : M) : Prop := Language.Structure.RelMap (L := L4) (M := M) (n := 1) R4.y ![a]
def Mr (a b c : M) : Prop := Language.Structure.RelMap (L := L4) (M := M) (n := 3) R4.r ![a, b, c]
variable {n : ℕ} (a : Fin n → M)
lemma s_ex (φ : Fm (n+1)) : (ex φ).Sat a ↔ ∃ x : M, φ.Sat (Fin.snoc a x : Fin (n+1) → M) := by
  show ((∀ x : M, φ.Sat (Fin.snoc a x : Fin (n+1) → M) → False) → False) ↔ _
  constructor
  · intro h; by_contra hn; exact h fun x hx => hn ⟨x, hx⟩
  · rintro ⟨x, hx⟩ h; exact h x hx
lemma s_an (φ ψ : Fm n) : (an φ ψ).Sat a ↔ φ.Sat a ∧ ψ.Sat a := by
  show ((φ.Sat a → ψ.Sat a → False) → False) ↔ _
  tauto
lemma s_all (φ : Fm (n+1)) : (Form.all φ : Fm n).Sat a ↔
  ∀ x : M, φ.Sat (Fin.snoc a x : Fin (n+1) → M) := Iff.rfl
lemma s_imp (φ ψ : Fm n) : (Form.imp φ ψ : Fm n).Sat a ↔ (φ.Sat a → ψ.Sat a) := Iff.rfl
lemma s_q (i j : Fin n) : (fq i j).Sat a ↔ a i = a j := Iff.rfl
lemma s_e (i j : Fin n) : (fe i j).Sat a ↔ Me (a i) (a j) := by
  unfold Me
  have : ![a i, a j] = fun k => ((![.var i, .var j] : Fin 2 → L4.Term (Fin n)) k).realize a := by
    funext k; fin_cases k <;> rfl
  rw [this]; exact Iff.rfl
lemma s_x (i : Fin n) : (fx i).Sat a ↔ Mx (a i) := by
  unfold Mx
  have : ![a i] = fun k => ((![.var i] : Fin 1 → L4.Term (Fin n)) k).realize a := by
    funext k; fin_cases k; rfl
  rw [this]; exact Iff.rfl
lemma s_y (i : Fin n) : (fy i).Sat a ↔ My (a i) := by
  unfold My
  have : ![a i] = fun k => ((![.var i] : Fin 1 → L4.Term (Fin n)) k).realize a := by
    funext k; fin_cases k; rfl
  rw [this]; exact Iff.rfl
lemma s_r (i j l : Fin n) : (fr i j l).Sat a ↔ Mr (a i) (a j) (a l) := by
  unfold Mr
  have : ![a i, a j, a l] =
      fun k => ((![.var i, .var j, .var l] : Fin 3 → L4.Term (Fin n)) k).realize a := by
    funext k; fin_cases k <;> rfl
  rw [this]; exact Iff.rfl
end

def c1 : Fm 0 := ex (fq 0 0)
def c2 : Fm 0 := .all (.all (.all (.all (.all (.imp (fr 0 1 2) (.imp (fr 0 3 4)
  (an (an (.imp (fq 1 3) (fq 2 4)) (.imp (fq 2 4) (fq 1 3)))
    (an (.imp (fe 1 3) (fe 2 4)) (.imp (fe 2 4) (fe 1 3))))))))))
def c3 : Fm 0 := .all (.all (.imp (fx 1) (ex (an (fy 2) (ex (an (fr 3 1 2)
  (.all (.all (.imp (fr 0 4 5) (fr 3 4 5))))))))))
def c4 : Fm 0 := .all (.all (.imp (fy 1) (ex (an (fx 2) (ex (an (fr 3 2 1)
  (.all (.all (.imp (fr 0 4 5) (fr 3 4 5))))))))))
def φ4 : Fm 0 := an (an c1 c2) (an c3 c4)

lemma t4 (M : Type u) [L4.Structure M] : φ4.True M ↔
    ((∃ p : M, p = p) ∧ (∀ p x y x' y' : M, Mr p x y → Mr p x' y' →
      ((x = x' → y = y') ∧ (y = y' → x = x')) ∧ ((Me x x' → Me y y') ∧ (Me y y' → Me x x')))) ∧
    ((∀ p x : M, Mx x → ∃ y, My y ∧ ∃ q, Mr q x y ∧ ∀ u v, Mr p u v → Mr q u v) ∧
     (∀ p y : M, My y → ∃ x, Mx x ∧ ∃ q, Mr q x y ∧ ∀ u v, Mr p u v → Mr q u v)) := by
  unfold Form.True φ4 c1 c2 c3 c4
  simp only [s_an, s_ex, s_all, s_imp, s_q, s_e, s_x, s_y, s_r]
  exact Iff.rfl

lemma sim4 : IsSimilarityNotion.{u} S4 φ4 := by
  rintro A B ⟨M, str, hM, ⟨ea⟩, ⟨eb⟩⟩
  letI : L4.Structure M := str
  obtain ⟨⟨⟨m, -⟩, h2⟩, h3, h4⟩ := (t4 M).1 hM
  have hb : BF (part S4 S4.X M) (part S4 S4.Y M) := by
    refine ⟨{p | ∃ m : M, p = fun x y => Mr m x.1 y.1}, ⟨_, m, rfl⟩, ?_⟩
    rintro p ⟨m, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y x' y' h h'
      obtain ⟨⟨a, b⟩, c, d⟩ := h2 _ _ _ _ _ h h'
      refine ⟨⟨fun h => Subtype.ext (a (congrArg _ h)), fun h => Subtype.ext (b (congrArg _ h))⟩, ?_⟩
      rw [E_part, E_part]
      exact ⟨c, d⟩
    · intro x
      obtain ⟨y, hy, q, hq, h⟩ := h3 m x.1 x.2
      exact ⟨⟨y, hy⟩, _, ⟨q, rfl⟩, fun _ _ => h _ _, hq⟩
    · intro x
      obtain ⟨y, hy, q, hq, h⟩ := h4 m x.1 x.2
      exact ⟨⟨y, hy⟩, _, ⟨q, rfl⟩, fun _ _ => h _ _, hq⟩
  intro ψ
  exact ((BF.elem omegaOne (iso_BF ea) ψ).symm.trans (BF.elem _ hb ψ)).trans
    (BF.elem _ (iso_BF eb) ψ)

section
variable {A B : Type u} [Language.graph.Structure A] [Language.graph.Structure B]
  (P : Set (A → B → Prop))
abbrev MM := A ⊕ B ⊕ {p // p ∈ P}
def eR : MM P → MM P → Prop
  | .inl a, .inl a' => E a a'
  | .inr (.inl a), .inr (.inl a') => E a a'
  | _, _ => False
def xR : MM P → Prop
  | .inl _ => True
  | _ => False
def yR : MM P → Prop
  | .inr (.inl _) => True
  | _ => False
def rR : MM P → MM P → MM P → Prop
  | .inr (.inr p), .inl a, .inr (.inl b) => p.1 a b
  | _, _, _ => False
def rel4 : {n : ℕ} → R4 n → (Fin n → MM P) → Prop
  | _, .e, v => eR P (v 0) (v 1)
  | _, .x, v => xR P (v 0)
  | _, .y, v => yR P (v 0)
  | _, .r, v => rR P (v 0) (v 1) (v 2)
def str4 : L4.Structure (MM P) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => rel4 P r v
end

lemma sim_of_BF {A B : Str.{u}} (h : BF A B) : Similar S4 φ4 A B := by
  obtain ⟨P, ⟨p0, hp0⟩, hP⟩ := h
  letI i1 : L4.Structure (MM P) := str4 P
  letI i2 : S4.L.Structure (MM P) := i1
  refine ⟨MM P, i2, (t4 _).2 ⟨⟨⟨.inr (.inr ⟨p0, hp0⟩), rfl⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro p x y x' y' h h'
    change rR P p x y at h
    change rR P p x' y' at h'
    show _ ∧ ((eR P x x' → eR P y y') ∧ (eR P y y' → eR P x x'))
    rcases p with p | p | p <;> rcases x with x | x | x <;> rcases y with y | y | y <;>
      first | exact h.elim | skip
    rcases x' with x' | x' | x' <;> rcases y' with y' | y' | y' <;> first | exact h'.elim | skip
    have := (hP p.1 p.2).1 _ _ _ _ h h'
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, this.2.1, this.2.2⟩
    · rw [this.1.1 (Sum.inl.inj h)]
    · rw [this.1.2 (Sum.inl.inj (Sum.inr.inj h))]
  · intro p x hx
    change xR P x at hx
    rcases x with x | x | x
    · have : ∃ p' ∈ P, ∀ u v, rR P p u v → rR P (.inr (.inr ⟨p0, hp0⟩)) u v ∨ True := 
        ⟨p0, hp0, fun _ _ _ => Or.inr trivial⟩
      have h1 : ∃ p' : {p // p ∈ P}, ∀ u v, rR P p u v → rR P (.inr (.inr p')) u v := by
        rcases p with p | p | p
        · exact ⟨⟨p0, hp0⟩, fun _ _ h => h.elim⟩
        · exact ⟨⟨p0, hp0⟩, fun _ _ h => h.elim⟩
        · exact ⟨p, fun _ _ h => h⟩
      obtain ⟨p', hp'⟩ := h1
      obtain ⟨y, q, hq, hpq, hxy⟩ := (hP p'.1 p'.2).2.1 x
      refine ⟨.inr (.inl y), trivial, .inr (.inr ⟨q, hq⟩), hxy, fun u v h => ?_⟩
      have h := hp' u v h
      rcases u with u | u | u <;> rcases v with v | v | v <;> first | exact h.elim | exact hpq _ _ h
    · exact hx.elim
    · exact hx.elim
  · intro p x hx
    change yR P x at hx
    rcases x with x | x | x
    · exact hx.elim
    · have h1 : ∃ p' : {p // p ∈ P}, ∀ u v, rR P p u v → rR P (.inr (.inr p')) u v := by
        rcases p with p | p | p
        · exact ⟨⟨p0, hp0⟩, fun _ _ h => h.elim⟩
        · exact ⟨⟨p0, hp0⟩, fun _ _ h => h.elim⟩
        · exact ⟨p, fun _ _ h => h⟩
      obtain ⟨p', hp'⟩ := h1
      obtain ⟨y, q, hq, hpq, hxy⟩ := (hP p'.1 p'.2).2.2 x
      refine ⟨.inl y, trivial, .inr (.inr ⟨q, hq⟩), hxy, fun u v h => ?_⟩
      have h := hp' u v h
      rcases u with u | u | u <;> rcases v with v | v | v <;> first | exact h.elim | exact hpq _ _ h
    · exact hx.elim
  · let f : A → part S4 S4.X (MM P) := fun a => ⟨.inl a, trivial⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h; exact Sum.inl.inj (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        change xR P x at hx
        rcases x with x | x | x
        · exact ⟨x, rfl⟩
        · exact hx.elim
        · exact hx.elim
    refine ⟨Language.Equiv.symm ⟨Equiv.ofBijective f hf, fun g => isEmptyElim g, ?_⟩⟩
    intro n r v
    cases r
    exact (E_of v).symm
  · let f : B → part S4 S4.Y (MM P) := fun a => ⟨.inr (.inl a), trivial⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h; exact Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        change yR P x at hx
        rcases x with x | x | x
        · exact hx.elim
        · exact ⟨x, rfl⟩
        · exact hx.elim
    refine ⟨Language.Equiv.symm ⟨Equiv.ofBijective f hf, fun g => isEmptyElim g, ?_⟩⟩
    intro n r v
    cases r
    exact (E_of v).symm

/-! well orders -/
def wo (o : Ordinal.{u}) : Str.{u} where
  α := o.ToType
  str :=
    { funMap := fun f _ => isEmptyElim f
      RelMap := fun {n} r => match n, r with
        | _, .adj => fun v => v 0 < v 1 }

lemma wo_ty {α β : Ordinal.{u}} {P : Set (wo α → wo β → Prop)} (hP : Sys P) (a : α.ToType) :
    ∀ p ∈ P, ∀ b : β.ToType, p a b →
      Ordinal.typein (α := α.ToType) (· < ·) a = Ordinal.typein (α := β.ToType) (· < ·) b := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro p hp b hab
    apply le_antisymm
    · refine le_of_forall_lt fun o ho => ?_
      obtain ⟨c, rfl⟩ := Ordinal.typein_surj (α := α.ToType) (· < ·)
        (ho.trans (Ordinal.typein_lt_type _ a))
      have hc : c < a := (Ordinal.typein_lt_typein (α := α.ToType) (· < ·)).1 ho
      obtain ⟨d, q, hq, hpq, hcd⟩ := (hP p hp).2.1 c
      have hd : @LT.lt β.ToType _ d b := ((hP q hq).1 _ _ _ _ hcd (hpq _ _ hab)).2.1 hc
      rw [ih c hc q hq d hcd]
      exact (Ordinal.typein_lt_typein (α := β.ToType) (· < ·)).2 hd
    · refine le_of_forall_lt fun o ho => ?_
      obtain ⟨d, rfl⟩ := Ordinal.typein_surj (α := β.ToType) (· < ·)
        (ho.trans (Ordinal.typein_lt_type _ b))
      have hd : d < b := (Ordinal.typein_lt_typein (α := β.ToType) (· < ·)).1 ho
      obtain ⟨c, q, hq, hpq, hcd⟩ := (hP p hp).2.2 d
      have hc : @LT.lt α.ToType _ c a := ((hP q hq).1 _ _ _ _ hcd (hpq _ _ hab)).2.2 hd
      rw [← ih c hc q hq d hcd]
      exact (Ordinal.typein_lt_typein (α := α.ToType) (· < ·)).2 hc

lemma wo_eq {α β : Ordinal.{u}} (h : BF (wo α) (wo β)) : α = β := by
  obtain ⟨P, ⟨p, hp⟩, hP⟩ := h
  apply le_antisymm
  · refine le_of_forall_lt fun o ho => ?_
    obtain ⟨c, rfl⟩ := Ordinal.typein_surj (α := α.ToType) (· < ·)
      (by rw [Ordinal.type_toType]; exact ho)
    obtain ⟨d, q, hq, hpq, hcd⟩ := (hP p hp).2.1 c
    rw [wo_ty hP c q hq d hcd]
    simpa using Ordinal.typein_lt_type (α := β.ToType) (· < ·) d
  · refine le_of_forall_lt fun o ho => ?_
    obtain ⟨d, rfl⟩ := Ordinal.typein_surj (α := β.ToType) (· < ·)
      (by rw [Ordinal.type_toType]; exact ho)
    obtain ⟨c, q, hq, hpq, hcd⟩ := (hP p hp).2.2 d
    rw [← wo_ty hP c q hq d hcd]
    simpa using Ordinal.typein_lt_type (α := α.ToType) (· < ·) c

lemma strict : ∃ A B : StrNE.{u}, ElemEquiv omegaOne A.1 B.1 ∧ ¬ ElemEquiv infinity.{u} A.1 B.1 := by
  have h := not_injective_of_ordinal (α := Set (Form Language.graph omegaOne 0))
    (fun o : Ordinal.{u} => {φ | φ.True (wo (Order.succ o))})
  unfold Function.Injective at h
  push Not at h
  obtain ⟨a, b, hab, hne⟩ := h
  have hn : ∀ o : Ordinal.{u}, Nonempty (wo (Order.succ o)) := fun o =>
    Ordinal.nonempty_toType_iff.2 (Order.succ_ne_bot o)
  refine ⟨⟨_, hn a⟩, ⟨_, hn b⟩, fun φ => Set.ext_iff.1 hab φ, fun h => hne ?_⟩
  exact Order.succ_injective (wo_eq (elem_BF (cov_inf _) (cov_inf _) h))

lemma eqv {J : Type w} (idx : J → Type v) : Equivalence (ElemEquiv.{u} idx) :=
  ⟨fun _ _ => Iff.rfl, fun h φ => (h φ).symm, fun h h' φ => (h φ).trans (h' φ)⟩

lemma inf_om {A B : Str.{u}} (h : ElemEquiv infinity.{u} A B) : ElemEquiv omegaOne A B :=
  BF.elem _ (elem_BF (cov_inf _) (cov_inf _) h)

lemma approx_iff (A B : Str.{u}) : Approx omegaOne A B ↔ ElemEquiv infinity.{u} A B := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => obtain ⟨S, φ, h1, h2⟩ := h; exact key S φ h1 h2
    | refl _ => exact (eqv _).refl _
    | symm _ _ _ h => exact (eqv _).symm h
    | trans _ _ _ _ _ h h' => exact (eqv _).trans h h'
  · intro h
    exact .rel _ _ ⟨S4, φ4, sim4, sim_of_BF (elem_BF (cov_inf _) (cov_inf _) h)⟩

lemma some_iff (S : SimLang) (U : S.L.Relations 1) (M : Type u) [S.L.Structure M] :
    (someIn (idx := omegaOne) S U).True M ↔ (carrier S U M).Nonempty := by
  have e : ∀ x : M, (fun i => ((![.var 0] : Fin 1 → S.L.Term (Fin 1)) i).realize
      (Fin.snoc (Fin.elim0 : Fin 0 → M) x : Fin 1 → M)) = ![x] := by
    intro x; funext i; fin_cases i; rfl
  show ((∀ x : M, Language.Structure.RelMap U (fun i => ((![.var 0] : Fin 1 → S.L.Term (Fin 1)) i).realize
      (Fin.snoc (Fin.elim0 : Fin 0 → M) x : Fin 1 → M)) → False) → False) ↔ _
  simp only [e]
  constructor
  · intro h; by_contra hn; exact h fun x hx => hn ⟨x, hx⟩
  · rintro ⟨x, hx⟩ h; exact h x hx

lemma guard_iff (S : SimLang) (φ : Form S.L omegaOne 0) (M : Type u) [S.L.Structure M] :
    (guard S φ).True M ↔ (carrier S S.X M).Nonempty ∧ (carrier S S.Y M).Nonempty ∧ φ.True M := by
  rw [← some_iff, ← some_iff]
  show (((someIn (idx := omegaOne) S S.X).True M → (someIn (idx := omegaOne) S S.Y).True M →
    φ.True M → False) → False) ↔ _
  tauto

lemma ne1 (S : SimLang) (φ : Form S.L omegaOne 0) (A B : StrNE.{u}) :
    SimilarNE S φ A B ↔ Similar S φ A.1 B.1 := by
  constructor
  · rintro ⟨M, _, s, h, _, _, h1, h2⟩; exact ⟨M, s, h, h1, h2⟩
  · rintro ⟨M, s, h, ⟨h1⟩, ⟨h2⟩⟩
    obtain ⟨a⟩ := A.2
    obtain ⟨b⟩ := B.2
    exact ⟨M, ⟨(h1.symm a).1⟩, s, h, ⟨_, (h1.symm a).2⟩, ⟨_, (h2.symm b).2⟩, ⟨h1⟩, ⟨h2⟩⟩

lemma ne2 (S : SimLang) (φ : Form S.L omegaOne 0) (A B : StrNE.{u}) :
    SimilarNE S φ A B ↔ Similar S (guard S φ) A.1 B.1 := by
  constructor
  · rintro ⟨M, _, s, h, hx, hy, h1, h2⟩; exact ⟨M, s, (guard_iff S φ M).2 ⟨hx, hy, h⟩, h1, h2⟩
  · rintro ⟨M, s, h, h1, h2⟩
    obtain ⟨hx, hy, h⟩ := (guard_iff S φ M).1 h
    exact ⟨M, ⟨hx.some⟩, s, h, hx, hy, h1, h2⟩

lemma ne3 (S : SimLang) (φ : Form S.L omegaOne 0) :
    IsSimilarityNotionNE.{u} S φ ↔ IsSimilarityNotion.{u} S (guard S φ) := by
  constructor
  · rintro H A B hs
    have hs' := hs
    obtain ⟨M, s, h, ⟨h1⟩, ⟨h2⟩⟩ := hs'
    obtain ⟨hx, hy, h⟩ := (guard_iff S φ M).1 h
    exact H ⟨A, ⟨h1 ⟨_, hx.some_mem⟩⟩⟩ ⟨B, ⟨h2 ⟨_, hy.some_mem⟩⟩⟩ ((ne2 S φ _ _).2 hs)
  · intro H A B hs
    exact H _ _ ((ne2 S φ _ _).1 hs)

lemma ne0 (S : SimLang) (φ : Form S.L omegaOne 0) (h : IsSimilarityNotion.{u} S φ) :
    IsSimilarityNotionNE.{u} S φ := fun A B hs => h _ _ ((ne1 S φ A B).1 hs)

lemma approxNE_iff (A B : StrNE.{u}) : ApproxNE omegaOne A B ↔ ElemEquiv infinity.{u} A.1 B.1 := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨S, φ, h1, h2⟩ := h
      exact key S _ ((ne3 S φ).1 h1) ((ne2 S φ _ _).1 h2)
    | refl _ => exact (eqv _).refl _
    | symm _ _ _ h => exact (eqv _).symm h
    | trans _ _ _ _ _ h h' => exact (eqv _).trans h h'
  · intro h
    exact .rel _ _ ⟨S4, φ4, ne0 _ _ sim4,
      (ne1 _ _ _ _).2 (sim_of_BF (elem_BF (cov_inf _) (cov_inf _) h))⟩

lemma ne_iff {A B : Str.{u}} (h : ElemEquiv omegaOne A B) : Nonempty A ↔ Nonempty B := by
  have h1 : (∀ _ : A, False) ↔ (∀ _ : B, False) := h (.all .falsum)
  rw [← not_iff_not, not_nonempty_iff, not_nonempty_iff, isEmpty_iff, isEmpty_iff]
  exact h1

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_415596.main := by
  obtain ⟨A, B, h1, h2⟩ := strict
  refine ⟨⟨fun A B h => inf_om ((approxNE_iff A B).1 h),
      ⟨A, B, h1, fun h => h2 ((approxNE_iff A B).1 h)⟩, approxNE_iff⟩,
    ⟨fun A B h => inf_om ((approx_iff A B).1 h),
      ⟨A.1, B.1, h1, fun h => h2 ((approx_iff _ _).1 h)⟩, approx_iff⟩,
    fun S φ => ⟨ne0 S φ, ne3 S φ, fun A B => ⟨ne1 S φ A B, ne2 S φ A B⟩⟩,
    fun A B => (approxNE_iff A B).trans (approx_iff _ _).symm, fun A B => ne_iff⟩
