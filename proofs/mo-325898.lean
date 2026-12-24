import OMAStatements.S_mo_325898
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

open OMA.S_mo_325898

namespace OMA.MoHelper

variable {G : DualGraph} {o u v w : Fin G.numV} {p q : List (OrientedEdge G)}

lemma rr (e : OrientedEdge G) : e.rev.rev = e := by
  rcases e with ⟨i, _ | _⟩ <;> rfl

lemma rs (e : OrientedEdge G) : e.rev.start = e.finish := by
  rcases e with ⟨i, _ | _⟩ <;> rfl

lemma rf (e : OrientedEdge G) : e.rev.finish = e.start := by
  rcases e with ⟨i, _ | _⟩ <;> rfl

lemma joinW (h : IsWalk G u v p) (k : IsWalk G v w q) : IsWalk G u w (p ++ q) := by
  induction p generalizing u with
  | nil => cases h; exact k
  | cons a t ih => exact ⟨h.1, ih h.2⟩

lemma revW (h : IsWalk G u v p) : IsWalk G v u (revPath p) := by
  induction p generalizing u with
  | nil => cases h; rfl
  | cons a t ih =>
    rw [show revPath (a :: t) = revPath t ++ [a.rev] by simp [revPath]]
    exact joinW (ih h.2) ⟨rs a, (rf a).trans h.1⟩

lemma ra (p q : List (OrientedEdge G)) :
    revPath (p ++ q) = revPath q ++ revPath p := by simp [revPath]

lemma rrp (p : List (OrientedEdge G)) : revPath (revPath p) = p := by
  simp [revPath, List.map_reverse, Function.comp_def, rr]

lemma post (t : List (OrientedEdge G)) (h : PathHomotopic G p q) :
    PathHomotopic G (p ++ t) (q ++ t) := by
  induction h with
  | rel h =>
    cases h with
    | cancel l r a =>
      simpa only [List.append_assoc, List.cons_append] using
        PathHomotopic.rel (EdgeHomotopyStep.cancel l (r ++ t) a)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

lemma pre (t : List (OrientedEdge G)) (h : PathHomotopic G p q) :
    PathHomotopic G (t ++ p) (t ++ q) := by
  induction h with
  | rel h =>
    cases h with
    | cancel l r a =>
      simpa only [List.append_assoc] using
        PathHomotopic.rel (EdgeHomotopyStep.cancel (t ++ l) r a)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

lemma leftC (p : List (OrientedEdge G)) : PathHomotopic G (revPath p ++ p) [] := by
  induction p with
  | nil => exact .refl _
  | cons a t ih =>
    refine .trans ?_ ih
    simpa [revPath, rr] using
      PathHomotopic.rel (EdgeHomotopyStep.cancel (revPath t) t a.rev)

lemma rightC (p : List (OrientedEdge G)) : PathHomotopic G (p ++ revPath p) [] := by
  simpa only [rrp] using leftC (revPath p)

lemma homRed (p : List (OrientedEdge G)) : PathHomotopic G p (reducePath p) := by
  induction p with
  | nil => exact .refl _
  | cons a t ih =>
    refine .trans (pre [a] ih) ?_
    rw [reducePath]
    cases reducePath t with
    | nil => exact .refl _
    | cons b r =>
      rw [consReduce]
      split
      · subst b; exact .rel (.cancel [] r a)
      · exact .refl _

lemma redFix (h : IsReduced p) : reducePath p = p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r => rw [reducePath, ih h.2, consReduce, if_neg h.1]

lemma redTail (p q : List (OrientedEdge G)) (h : IsReduced (reducePath q)) :
    reducePath (p ++ reducePath q) = reducePath (p ++ q) := by
  induction p with
  | nil => exact redFix h
  | cons a t ih => simp only [List.cons_append, reducePath, ih]

lemma piGroup (G : DualGraph) (o : Fin G.numV) :
    IsGroup (Pi1 G o) (Pi1.one G o) (Pi1.mul G o) (Pi1.inv G o) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    change PathHomotopic G ((a.path ++ b.path) ++ c.path) _
    rw [List.append_assoc]
    exact .refl _
  · intro x
    induction x using Quot.ind
    rfl
  · intro x
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    change PathHomotopic G (a.path ++ []) a.path
    rw [List.append_nil]
    exact .refl _
  · intro x
    induction x using Quot.ind with | _ a => exact Quot.sound (leftC a.path)
  · intro x
    induction x using Quot.ind with | _ a => exact Quot.sound (rightC a.path)

section Words

variable {S : Type} [DecidableEq S]

lemma wordFix {l : List (SignedGen S)} (h : IsReducedWord l) : reduceWord l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r => rw [reduceWord, ih h.2, consReduceWord, if_neg h.1]

lemma wordCancel (a : SignedGen S) (l : List (SignedGen S)) :
    reduceWord (a :: a.inv :: l) = reduceWord l := by
  have h : IsReducedWord (reduceWord l) := (FreeGroup.mkReduced l).reduced
  have ha : a.inv.inv = a := by rcases a with ⟨i, _ | _⟩ <;> rfl
  rw [reduceWord, reduceWord]
  generalize reduceWord l = t at *
  cases t with
  | nil => simp [consReduceWord]
  | cons b r =>
    rw [consReduceWord, ha]
    split
    · subst b
      cases r with
      | nil => rfl
      | cons c r => rw [consReduceWord, if_neg h.1]
    · simp [consReduceWord]

lemma wordPre (l : List (SignedGen S)) {x y : List (SignedGen S)}
    (h : reduceWord x = reduceWord y) : reduceWord (l ++ x) = reduceWord (l ++ y) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [List.cons_append, reduceWord, ih]

lemma wordExt {x y : FreeGroup S} (h : x.word = y.word) : x = y := by
  cases x; cases y; congr

variable {H : Type} [Group H]

def letter (f : S → H) (a : SignedGen S) : H := if a.pos then f a.gen else (f a.gen)⁻¹

omit [DecidableEq S] in
lemma letterInv (f : S → H) (a : SignedGen S) : letter f a.inv = (letter f a)⁻¹ := by
  rcases a with ⟨i, _ | _⟩ <;> simp [letter, SignedGen.inv]

def ev (f : S → H) : List (SignedGen S) → H
  | [] => 1
  | a :: t => letter f a * ev f t

omit [DecidableEq S] in
lemma evApp (f : S → H) (l t : List (SignedGen S)) :
    ev f (l ++ t) = ev f l * ev f t := by
  induction l <;> simp_all [ev, mul_assoc]

lemma evRed (f : S → H) (l : List (SignedGen S)) : ev f (reduceWord l) = ev f l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [reduceWord, ev, ← ih]
    cases reduceWord t with
    | nil => rfl
    | cons b r =>
      rw [consReduceWord]
      split
      · subst b; simp [ev, letterInv]
      · rfl

omit [DecidableEq S] in
lemma evRev (f : S → H) (l : List (SignedGen S)) : ev f (revWord l) = (ev f l)⁻¹ := by
  induction l with
  | nil => simp [revWord, ev]
  | cons a t ih =>
    rw [show revWord (a :: t) = revWord t ++ [a.inv] by simp [revWord]]
    simp [evApp, ih, ev, letterInv]

lemma universal (H : Type) (e : H) (m : H → H → H) (i : H → H) (h : IsGroup H e m i)
    (f : S → H) :
    ∃ F : FreeGroup S → H,
      (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv e m i F ∧
        ∀ s, F (FreeGroup.of s) = f s) ∧
      ∀ F' : FreeGroup S → H,
        (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv e m i F' ∧
          ∀ s, F' (FreeGroup.of s) = f s) → F' = F := by
  let _ : One H := ⟨e⟩
  let _ : Mul H := ⟨m⟩
  let _ : Inv H := ⟨i⟩
  let _ : Group H := Group.ofLeftAxioms h.1 h.2.1 h.2.2.2.1
  refine ⟨fun x => ev f x.word, ⟨⟨rfl, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    exact (evRed f _).trans (evApp f x.word y.word)
  · intro x
    exact (evRed f _).trans (evRev f x.word)
  · intro s
    exact mul_one (f s)
  · rintro F ⟨⟨h1, hm, hi⟩, hf⟩
    funext x
    rcases x with ⟨l, hl⟩
    induction l with
    | nil => exact h1
    | cons a t ih =>
      have ht : IsReducedWord t := by cases t; trivial; exact hl.2
      let g : FreeGroup S := ⟨[a], trivial⟩
      have hg : F g = letter f a := by
        rcases a with ⟨s, _ | _⟩
        · change F (FreeGroup.inv (FreeGroup.of s)) = i (f s)
          rw [hi, hf]
        · exact hf s
      have eq : (⟨a :: t, hl⟩ : FreeGroup S) = FreeGroup.mul g ⟨t, ht⟩ :=
        wordExt (wordFix hl).symm
      change F ⟨a :: t, hl⟩ = ev f (a :: t)
      rw [eq, hm, hg, ih ht]
      rfl

end Words

lemma countT {n : Nat} (T : Finset (Fin n)) :
    countTrue n (fun i => decide (i ∈ T)) = T.card := by
  rw [countTrue, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

lemma countF {n : Nat} (T : Finset (Fin n)) :
    countFalse n (fun i => decide (i ∈ T)) = n - T.card := by
  rw [countFalse, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have he : Tᶜ.card = n - T.card := by simp [Finset.card_compl]
  rw [← he]
  congr 1
  ext i
  simp

lemma cross (S : Finset (Fin G.numV)) (hp : IsWalk G u v p) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a : OrientedEdge G, a.start ∈ S ∧ a.finish ∉ S := by
  induction p generalizing u with
  | nil => cases hp; contradiction
  | cons a t ih =>
    by_cases h : a.finish ∈ S
    · exact ih hp.2 h
    · exact ⟨a, hp.1.symm ▸ hu, h⟩

lemma sameEdge (a b : OrientedEdge G) (h : b.edge = a.edge) : b = a ∨ b = a.rev := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;>
    change j = i at h <;> subst j <;> first | exact .inl rfl | exact .inr rfl

structure Tree (G : DualGraph) (o : Fin G.numV) where
  S : Finset (Fin G.numV)
  T : Finset (Fin G.numE)
  P : Fin G.numV → List (OrientedEdge G)
  root : o ∈ S
  base : P o = []
  size : T.card + 1 = S.card
  walk : ∀ v ∈ S, IsWalk G o v (P v)
  uses : ∀ v ∈ S, ∀ a ∈ P v, a.edge ∈ T
  step : ∀ a : OrientedEdge G, a.edge ∈ T →
    a.start ∈ S ∧ a.finish ∈ S ∧ PathHomotopic G (P a.start ++ [a]) (P a.finish)

lemma build (o : Fin G.numV) (hc : G.Connected) (k : Nat) (hk : k < G.numV) :
    ∃ t : Tree G o, t.S.card = k + 1 := by
  induction k with
  | zero =>
    refine ⟨⟨{o}, ∅, fun _ => [], by simp, rfl, by simp, ?_, by simp, by simp⟩, by simp⟩
    intro v hv
    simp at hv
    subst v
    rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    have hmiss : ∃ v, v ∉ t.S := by
      by_contra! h
      have hh : t.S = Finset.univ := by ext v; simp [h]
      rw [hh, Finset.card_univ, Fintype.card_fin] at ht
      omega
    obtain ⟨v, hv⟩ := hmiss
    obtain ⟨p, hp⟩ := hc o v
    obtain ⟨a, hs, hf⟩ := cross t.S hp t.root hv
    have ha : a.edge ∉ t.T := fun h => hf (t.step a h).2.1
    let P := fun x => if x = a.finish then t.P a.start ++ [a] else t.P x
    have old : ∀ x ∈ t.S, P x = t.P x := fun x hx =>
      if_neg (fun e : x = a.finish => hf (e ▸ hx))
    have new : P a.finish = t.P a.start ++ [a] := if_pos rfl
    refine ⟨⟨insert a.finish t.S, insert a.edge t.T, P, Finset.mem_insert_of_mem t.root,
      (old o t.root).trans t.base, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hf, t.size]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · rw [new]
        exact joinW (t.walk _ hs) ⟨rfl, rfl⟩
      · rw [old x h]
        exact t.walk _ h
    · intro x hx b hb
      rcases Finset.mem_insert.mp hx with rfl | h
      · rw [new, List.mem_append, List.mem_singleton] at hb
        rcases hb with h | rfl
        · exact Finset.mem_insert_of_mem (t.uses _ hs b h)
        · exact Finset.mem_insert_self _ _
      · rw [old x h] at hb
        exact Finset.mem_insert_of_mem (t.uses x h b hb)
    · intro b hb
      rcases Finset.mem_insert.mp hb with h | h
      · rcases sameEdge a b h with rfl | rfl
        · rw [old _ hs, new]
          exact ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_self _ _, .refl _⟩
        · rw [rs, rf, new, old _ hs]
          refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hs, ?_⟩
          simpa using PathHomotopic.rel (EdgeHomotopyStep.cancel (t.P a.start) [] a)
      · obtain ⟨h₁, h₂, h₃⟩ := t.step b h
        rw [old _ h₁, old _ h₂]
        exact ⟨Finset.mem_insert_of_mem h₁, Finset.mem_insert_of_mem h₂, h₃⟩
    · exact (Finset.card_insert_of_notMem hf).trans (congrArg Nat.succ ht)

namespace Tree

variable (t : Tree G o)

def flag (i : Fin G.numE) := decide (i ∈ t.T)

abbrev Chord := NonTreeEdge G t.flag

def enc (a : OrientedEdge G) : List (SignedGen t.Chord) :=
  if h : t.flag a.edge = false then [⟨⟨a.edge, h⟩, a.forward⟩] else []

def code (p : List (OrientedEdge G)) := p.flatMap t.enc

lemma codeApp (p q : List (OrientedEdge G)) :
    t.code (p ++ q) = t.code p ++ t.code q := by simp [code]

lemma invariant (h : PathHomotopic G p q) :
    reduceWord (t.code p) = reduceWord (t.code q) := by
  induction h with
  | rel h =>
    cases h with
    | cancel l r a =>
      rw [codeApp, codeApp]
      apply wordPre
      change reduceWord (t.enc a ++ (t.enc a.rev ++ t.code r)) = _
      by_cases ha : t.flag a.edge = false
      · simp only [enc, OrientedEdge.rev, ha, ↓reduceDIte, List.singleton_append]
        exact wordCancel (S := t.Chord) ⟨⟨a.edge, ha⟩, a.forward⟩ _
      · simp [enc, OrientedEdge.rev, ha]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

lemma vanish (h : ∀ a ∈ p, a.edge ∈ t.T) : t.code p = [] := by
  induction p with
  | nil => rfl
  | cons a r ih =>
    change t.enc a ++ t.code r = []
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [enc, flag, h a (by simp)]

def around (a : OrientedEdge G) := t.P a.start ++ [a] ++ revPath (t.P a.finish)

def gen (s : SignedGen t.Chord) := t.around ⟨s.gen.val, s.pos⟩

def back (l : List (SignedGen t.Chord)) := l.flatMap t.gen

lemma backApp (l r : List (SignedGen t.Chord)) :
    t.back (l ++ r) = t.back l ++ t.back r := by simp [back]

lemma backWalk (full : ∀ x, x ∈ t.S) (l : List (SignedGen t.Chord)) :
    IsWalk G o o (t.back l) := by
  induction l with
  | nil => rfl
  | cons s r ih =>
    let a : OrientedEdge G := ⟨s.gen.val, s.pos⟩
    exact joinW (joinW (joinW (t.walk _ (full a.start)) ⟨rfl, rfl⟩)
      (revW (t.walk _ (full a.finish)))) ih

lemma genInv (s : SignedGen t.Chord) : t.gen s.inv = revPath (t.gen s) := by
  let a : OrientedEdge G := ⟨s.gen.val, s.pos⟩
  change t.around a.rev = revPath (t.around a)
  simp only [around, rs, rf, ra, rrp, List.append_assoc]
  rfl

lemma backRev (l : List (SignedGen t.Chord)) : t.back (revWord l) = revPath (t.back l) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [show revWord (a :: r) = revWord r ++ [a.inv] by simp [revWord], backApp, ih]
    change _ = revPath (t.gen a ++ t.back r)
    rw [ra]
    simp [back, genInv]

lemma backRed (l : List (SignedGen t.Chord)) :
    PathHomotopic G (t.back (reduceWord l)) (t.back l) := by
  induction l with
  | nil => exact .refl _
  | cons a r ih =>
    refine .trans ?_ (pre (t.gen a) ih)
    rw [reduceWord]
    cases reduceWord r with
    | nil => exact .refl _
    | cons b s =>
      rw [consReduceWord]
      split
      · subst b
        simpa [back, genInv] using post (t.back s) (rightC (t.gen a)).symm
      · exact .refl _

lemma codeBack (full : ∀ x, x ∈ t.S) (l : List (SignedGen t.Chord)) :
    t.code (t.back l) = l := by
  have hp (x) := t.vanish (t.uses x (full x))
  have hr (x) : t.code (revPath (t.P x)) = [] := by
    apply t.vanish
    intro a ha
    simp only [revPath, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact t.uses _ (full x) b hb
  induction l with
  | nil => rfl
  | cons s r ih =>
    change t.code (t.gen s ++ t.back r) = _
    rw [codeApp, ih, gen, around, codeApp, codeApp, hp, hr]
    simp [code, enc, s.gen.property]

lemma bridgeEdge (a : OrientedEdge G) :
    PathHomotopic G (t.back (t.enc a) ++ t.P a.finish) (t.P a.start ++ [a]) := by
  by_cases h : t.flag a.edge = false
  · have eq : t.back (t.enc a) = t.around a := by simp [enc, h, back, gen]
    rw [eq, around, List.append_assoc]
    simpa only [List.append_nil] using pre (t.P a.start ++ [a]) (leftC (t.P a.finish))
  · have ha : a.edge ∈ t.T := by simpa [flag] using h
    have eq : t.enc a = [] := by simp [enc, h]
    rw [eq]
    exact (t.step a ha).2.2.symm

lemma bridge (h : IsWalk G u v p) :
    PathHomotopic G (t.back (t.code p) ++ t.P v) (t.P u ++ p) := by
  induction p generalizing u with
  | nil =>
    cases h
    rw [List.append_nil]
    exact .refl _
  | cons a r ih =>
    change PathHomotopic G (t.back (t.enc a ++ t.code r) ++ t.P v) _
    rw [backApp, List.append_assoc, ← h.1]
    refine .trans (pre _ (ih h.2)) ?_
    simpa only [List.append_assoc, List.singleton_append] using post r (t.bridgeEdge a)

def phi : Pi1 G o → FreeGroup t.Chord :=
  Quot.lift (fun a => FreeGroup.mkReduced (t.code a.path))
    (fun _ _ h => wordExt (t.invariant h))

def psi (full : ∀ x, x ∈ t.S) (y : FreeGroup t.Chord) : Pi1 G o :=
  Quot.mk _ ⟨t.back y.word, t.backWalk full y.word⟩

lemma iso (full : ∀ x, x ∈ t.S) :
    IsGroupIso (Pi1.one G o) (Pi1.mul G o) (Pi1.inv G o)
      FreeGroup.one FreeGroup.mul FreeGroup.inv t.phi (t.psi full) := by
  have l (x) : t.psi full (t.phi x) = x := by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    refine PathHomotopic.trans (t.backRed (t.code a.path)) ?_
    simpa only [t.base, List.append_nil, List.nil_append] using t.bridge a.isWalk
  have r (y) : t.phi (t.psi full y) = y := by
    apply wordExt
    change reduceWord (t.code (t.back y.word)) = y.word
    rw [t.codeBack full, wordFix y.reduced]
  have m (x y) : t.psi full (FreeGroup.mul x y) = Pi1.mul G o (t.psi full x) (t.psi full y) := by
    apply Quot.sound
    have h := t.backRed (x.word ++ y.word)
    rw [backApp] at h
    exact h
  have i (x) : t.psi full (FreeGroup.inv x) = Pi1.inv G o (t.psi full x) := by
    apply Quot.sound
    have h := t.backRed (revWord x.word)
    rw [backRev] at h
    exact h
  have inj : Function.Injective (t.psi full) := Function.LeftInverse.injective r
  refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, m, i⟩, l, r⟩
  · intro x y
    apply inj
    rw [m, l, l, l]
  · intro x
    apply inj
    rw [i, l, l]

end Tree

lemma vertEq {x y : UnivCoverVert G o} (he : x.endpoint = y.endpoint)
    (hp : x.path = y.path) : x = y := by
  cases x; cases y; congr

lemma contract (n : Nat) (x : UnivCoverVert G o) (h : x.path.length ≤ n) :
    iterateContract G o n x = univRoot G o := by
  induction n generalizing x with
  | zero =>
    rcases x with ⟨v, p, hw, hr⟩
    change p.length ≤ 0 at h
    have he := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst p
    cases hw
    rfl
  | succ n ih =>
    rw [iterateContract]
    apply ih
    change x.path.dropLast.length ≤ n
    rw [List.length_dropLast]
    omega

lemma liftClosed (x : UnivCoverVert G o) (hw : IsWalk G x.endpoint x.endpoint p)
    (h : liftWalk G o x p hw = x) : PathHomotopic G p [] := by
  have he : reducePath (x.path ++ p) = x.path := congrArg UnivCoverVert.path h
  have hp := homRed (x.path ++ p)
  rw [he] at hp
  have hc := leftC x.path
  have h₁ := post p hc.symm
  rw [List.append_assoc] at h₁
  exact .trans h₁ (.trans (pre _ hp) hc)

lemma free (g : Pi1 G o) (x : UnivCoverVert G o) (h : deckAction G o g x = x) :
    g = Pi1.one G o := by
  induction g using Quot.ind with | _ a =>
  have he : reducePath (a.path ++ x.path) = x.path := congrArg UnivCoverVert.path h
  have hp := homRed (a.path ++ x.path)
  rw [he] at hp
  have hc := rightC x.path
  have h₁ := pre a.path hc.symm
  rw [List.append_nil, ← List.append_assoc] at h₁
  exact Quot.sound (PathHomotopic.trans h₁ (.trans (post _ hp) hc))

lemma fiber (x : UnivCoverVert G o) (hx : x.endpoint = o) :
    ∃ g : Pi1 G o, deckAction G o g (univRoot G o) = x ∧
      ∀ g' : Pi1 G o, deckAction G o g' (univRoot G o) = x → g' = g := by
  rcases x with ⟨v, p, hw, hr⟩
  change v = o at hx
  subst v
  refine ⟨Quot.mk _ ⟨p, hw⟩, vertEq rfl ?_, ?_⟩
  · change reducePath (p ++ []) = p
    rw [List.append_nil, redFix hr]
  · intro y
    induction y using Quot.ind with | _ a =>
    intro hy
    have he : reducePath (a.path ++ []) = p := congrArg UnivCoverVert.path hy
    rw [List.append_nil] at he
    have h := homRed a.path
    rw [he] at h
    exact Quot.sound h

end OMA.MoHelper

open OMA.MoHelper

theorem OMA.solution : type_of% @OMA.S_mo_325898.main := by
  constructor
  · intro R inst d G
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p
      induction p using Quot.ind with | _ a =>
      cases a <;> simp [deformRetract]
    · intro p
      induction p using Quot.ind with | _ a =>
      cases a <;> simp [deformRetract, embedGraph, retractToGraph]
    · intro s p
      induction p using Quot.ind with | _ a =>
      cases a <;> simp [deformRetract, embedGraph]
    · intro p
      induction p using Quot.ind with | _ a =>
      cases a <;> rfl
  · intro G o hc
    refine ⟨piGroup G o, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := build o hc (G.numV - 1) (by have := o.isLt; omega)
      have hs : t.S.card = G.numV := by have := o.isLt; omega
      have full : ∀ x, x ∈ t.S := by
        have eq : t.S = Finset.univ := Finset.eq_univ_of_card t.S (by simpa using hs)
        simp [eq]
      have hsize := t.size.trans hs
      refine ⟨t.flag, (congrArg Nat.succ (countT t.T)).trans hsize, ?_, t.phi, t.psi full, t.iso full, ?_⟩
      · have hb := Finset.card_le_univ t.T
        rw [Fintype.card_fin] at hb
        unfold Tree.flag
        rw [countF]
        omega
      · intro H e m i h f
        exact universal H e m i h f
    · refine ⟨?_, fun x _ hw => liftClosed x hw, fun x => contract _ x le_rfl,
        rfl, ?_, ?_, ?_, fun g x => free g x, fun x => fiber x⟩
      · intro x
        exact vertEq rfl (redFix x.isReduced)
      · intro g x
        induction g using Quot.ind
        rfl
      · intro x
        exact vertEq rfl (redFix x.isReduced)
      · intro g h x
        induction g using Quot.ind with | _ a =>
        induction h using Quot.ind with | _ b =>
        refine vertEq rfl ?_
        change reducePath ((a.path ++ b.path) ++ x.path) =
          reducePath (a.path ++ reducePath (b.path ++ x.path))
        rw [List.append_assoc]
        exact (redTail a.path (b.path ++ x.path) (deckAction G o (Quot.mk _ b) x).isReduced).symm
