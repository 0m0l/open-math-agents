import OMAStatements.S_mo_462618
import Mathlib

namespace OMA.W2663
open OMA.S_mo_462618

theorem isClique_iff {N : Nat} (I : Fin N → Fin N → Bool) (c : List (Fin N)) :
    IsClique I c ↔ c.Pairwise (fun a b => a.val < b.val ∧ I a b = true) := by
  induction c with
  | nil => simp [IsClique]
  | cons a cs ih => simp [IsClique, ih]

theorem cliquesFrom_ge {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : N ≤ k) :
    cliquesFrom I k = [[]] := by
  rw [cliquesFrom]; simp [Nat.not_lt.mpr hk]

theorem cliquesFrom_lt {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : k < N) :
    cliquesFrom I k = cliquesFrom I (k+1) ++
      ((cliquesFrom I (k+1)).filter (fun cs => cs.all (fun b => I ⟨k,hk⟩ b))).map (⟨k,hk⟩ :: ·) := by
  conv_lhs => rw [cliquesFrom]
  simp [hk]

theorem mem_cliquesFrom {N : Nat} (I : Fin N → Fin N → Bool) : ∀ (d k : Nat), N - k = d →
    ∀ c, c ∈ cliquesFrom I k ↔ IsClique I c ∧ ∀ b ∈ c, k ≤ b.val := by
  intro d
  induction d with
  | zero =>
    intro k hk c
    rw [cliquesFrom_ge I k (by omega)]
    constructor
    · intro h
      simp at h
      subst h
      simp [IsClique]
    · rintro ⟨-, h⟩
      cases c with
      | nil => simp
      | cons b cs =>
        have := h b (by simp)
        have := b.isLt
        omega
  | succ d ih =>
    intro k hk c
    have hkN : k < N := by omega
    rw [cliquesFrom_lt I k hkN]
    simp only [List.mem_append, List.mem_map, List.mem_filter, ih (k+1) (by omega)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨cs, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨h1, fun b hb => by have := h2 b hb; omega⟩
      · refine ⟨?_, ?_⟩
        · refine ⟨fun b hb => ⟨?_, ?_⟩, h1⟩
          · have := h2 b hb
            show k < b.val
            omega
          · simp only [List.all_eq_true] at h3
            exact h3 b hb
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact le_refl _
          · have := h2 b hb; omega
    · rintro ⟨h1, h2⟩
      cases c with
      | nil => left; exact ⟨h1, by simp⟩
      | cons b cs =>
        have hb := h2 b (by simp)
        obtain ⟨h1a, h1b⟩ := h1
        by_cases hbk : b.val = k
        · right
          have hbe : b = ⟨k, hkN⟩ := Fin.ext hbk
          refine ⟨cs, ⟨⟨h1b, fun x hx => ?_⟩, ?_⟩, by rw [hbe]⟩
          · have := (h1a x hx).1; omega
          · simp only [List.all_eq_true]
            intro x hx
            rw [← hbe]; exact (h1a x hx).2
        · left
          refine ⟨⟨h1a, h1b⟩, ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := (h1a x hx).1; omega

theorem nodup_cliquesFrom {N : Nat} (I : Fin N → Fin N → Bool) : ∀ (d k : Nat), N - k = d →
    (cliquesFrom I k).Nodup := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [cliquesFrom_ge I k (by omega)]
    simp
  | succ d ih =>
    intro k hk
    have hkN : k < N := by omega
    rw [cliquesFrom_lt I k hkN]
    have hr := ih (k+1) (by omega)
    rw [List.nodup_append]
    refine ⟨hr, ?_, ?_⟩
    · apply List.Nodup.map
      · intro x y hxy
        simpa using hxy
      · exact hr.filter _
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map, List.mem_filter] at hy
      obtain ⟨cs, -, rfl⟩ := hy
      have := ((mem_cliquesFrom I d (k+1) (by omega) _).1 hx).2 ⟨k, hkN⟩ (by simp)
      simp at this

theorem mem_allCliques {N : Nat} (I : Fin N → Fin N → Bool) (c : List (Fin N)) :
    c ∈ allCliques I ↔ IsClique I c := by
  unfold allCliques
  rw [mem_cliquesFrom I (N - 0) 0 rfl]
  simp

theorem nodup_allCliques {N : Nat} (I : Fin N → Fin N → Bool) : (allCliques I).Nodup :=
  nodup_cliquesFrom I (N - 0) 0 rfl

theorem mem_cliquesOfSize {N : Nat} (I : Fin N → Fin N → Bool) (s : Nat) (c : List (Fin N)) :
    c ∈ cliquesOfSize I s ↔ IsClique I c ∧ c.length = s := by
  unfold cliquesOfSize
  simp [mem_allCliques]

theorem nodup_cliquesOfSize {N : Nat} (I : Fin N → Fin N → Bool) (s : Nat) :
    (cliquesOfSize I s).Nodup := (nodup_allCliques I).filter _

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

def ins {N : Nat} (a : Fin N) : List (Fin N) → List (Fin N)
  | [] => [a]
  | x :: l => if a.val < x.val then a :: x :: l else x :: ins a l

def blkB {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (ws : List (List (Fin N))) : Bool :=
  ws.any (fun C => C.any (fun c => !(I c a)))

def app {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) :
    List (List (Fin N)) → List (List (Fin N))
  | [] => [[a]]
  | C :: rest => if blkB I a (C :: rest) then C :: app I a rest else ins a C :: rest

def nf {N : Nat} (I : Fin N → Fin N → Bool) (w : List (Fin N)) : List (List (Fin N)) :=
  w.foldl (fun ws a => app I a ws) []

theorem mem_ins {N : Nat} (a x : Fin N) (l : List (Fin N)) : x ∈ ins a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons y l ih =>
    simp only [ins]
    split_ifs
    · simp
    · simp [ih]; tauto

theorem blkB_iff {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (ws : List (List (Fin N))) :
    blkB I a ws = true ↔ ∃ c ∈ ws.flatten, I c a = false := by
  unfold blkB
  simp only [List.any_eq_true, List.mem_flatten, Bool.not_eq_true']
  constructor
  · rintro ⟨C, hC, c, hc, h⟩; exact ⟨c, ⟨C, hC, hc⟩, h⟩
  · rintro ⟨c, ⟨C, hC, hc⟩, h⟩; exact ⟨C, hC, c, hc, h⟩

theorem blkB_false {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (ws : List (List (Fin N)))
    (h : ¬ blkB I a ws = true) : ∀ c ∈ ws.flatten, I c a = true := by
  intro c hc
  by_contra h2
  exact h ((blkB_iff I a ws).2 ⟨c, hc, by simpa using h2⟩)

theorem mem_flatten_app {N : Nat} (I : Fin N → Fin N → Bool) (a x : Fin N)
    (ws : List (List (Fin N))) : x ∈ (app I a ws).flatten ↔ x = a ∨ x ∈ ws.flatten := by
  induction ws with
  | nil => simp [app]
  | cons C rest ih =>
    simp only [app]
    split_ifs
    · simp only [List.flatten_cons, List.mem_append, ih]; tauto
    · simp only [List.flatten_cons, List.mem_append, mem_ins]; tauto

theorem blkB_app {N : Nat} (I : Fin N → Fin N → Bool) (a b : Fin N) (hab : I a b = true)
    (ws : List (List (Fin N))) : blkB I b (app I a ws) = blkB I b ws := by
  rw [Bool.eq_iff_iff, blkB_iff, blkB_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [mem_flatten_app] at hc
    rcases hc with rfl | hc
    · rw [hab] at h; exact absurd h (by simp)
    · exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, (mem_flatten_app I a c ws).2 (Or.inr hc), h⟩

theorem ins_comm {N : Nat} (a b : Fin N) (hab : a.val ≠ b.val) (l : List (Fin N)) :
    ins a (ins b l) = ins b (ins a l) := by
  induction l with
  | nil =>
    simp only [ins]
    split_ifs <;> first | rfl | omega
  | cons x l ih =>
    by_cases h1 : a.val < x.val <;> by_cases h2 : b.val < x.val <;>
      simp only [ins, h1, h2, if_true, if_false, ih] <;> (try split_ifs) <;>
      first | rfl | omega

theorem app_comm {N : Nat} (I : Fin N → Fin N → Bool) (a b : Fin N) (hab : I a b = true)
    (hba : I b a = true) (hne : a.val ≠ b.val) (ws : List (List (Fin N))) :
    app I b (app I a ws) = app I a (app I b ws) := by
  induction ws with
  | nil =>
    have h1 : blkB I b [[a]] = false := by simp [blkB, hab]
    have h2 : blkB I a [[b]] = false := by simp [blkB, hba]
    simp only [app, h1, h2, ins, Bool.false_eq_true, if_false]
    split_ifs <;> first | rfl | (exfalso; omega)
  | cons C rest ih =>
    have e1 := blkB_app I a b hab (C :: rest)
    have e2 := blkB_app I b a hba (C :: rest)
    by_cases ha : blkB I a (C :: rest) = true <;> by_cases hb : blkB I b (C :: rest) = true
    · simp [app, ha, hb] at e1 e2 ⊢
      simp [e1, e2, ih]
    · simp [app, ha, hb] at e1 e2 ⊢
      simp [e1, e2]
    · simp [app, ha, hb] at e1 e2 ⊢
      simp [e1, e2]
    · simp [app, ha, hb] at e1 e2 ⊢
      simp [e1, e2, ins_comm a b hne]

theorem nf_snoc {N : Nat} (I : Fin N → Fin N → Bool) (w : List (Fin N)) (a : Fin N) :
    nf I (w ++ [a]) = app I a (nf I w) := by
  simp [nf, List.foldl_append]

theorem nf_swap {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (p q : List (Fin N))
    (a b : Fin N) (h : I a b = true) : nf I (p ++ a :: b :: q) = nf I (p ++ b :: a :: q) := by
  have hba : I b a = true := by rw [← hI.2 a b]; exact h
  have hne : a.val ≠ b.val := by
    intro e
    have : a = b := Fin.ext e
    subst this
    rw [hI.1 a] at h; exact absurd h (by simp)
  simp only [nf, List.foldl_append, List.foldl_cons]
  rw [app_comm I a b h hba hne]

def R {N : Nat} (I : Fin N → Fin N → Bool) : List (Fin N) → List (Fin N) → Prop :=
  Relation.EqvGen (TraceStep I)

theorem R_refl {N : Nat} (I : Fin N → Fin N → Bool) (u : List (Fin N)) : R I u u :=
  Relation.EqvGen.refl u

theorem R_symm {N : Nat} {I : Fin N → Fin N → Bool} {u v : List (Fin N)} (h : R I u v) :
    R I v u := Relation.EqvGen.symm _ _ h

theorem R_trans {N : Nat} {I : Fin N → Fin N → Bool} {u v w : List (Fin N)} (h : R I u v)
    (h2 : R I v w) : R I u w := Relation.EqvGen.trans _ _ _ h h2

theorem R_left {N : Nat} {I : Fin N → Fin N → Bool} (p : List (Fin N)) {u v : List (Fin N)}
    (h : R I u v) : R I (p ++ u) (p ++ v) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | swap p' q a b hab =>
      apply Relation.EqvGen.rel
      rw [← List.append_assoc, ← List.append_assoc]
      exact TraceStep.swap (p ++ p') q a b hab
  | refl x => exact R_refl I _
  | symm x y _ ih => exact R_symm ih
  | trans x y z _ _ ih1 ih2 => exact R_trans ih1 ih2

theorem R_right {N : Nat} {I : Fin N → Fin N → Bool} (q : List (Fin N)) {u v : List (Fin N)}
    (h : R I u v) : R I (u ++ q) (v ++ q) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | swap p' q' a b hab =>
      apply Relation.EqvGen.rel
      have e1 : (p' ++ a :: b :: q') ++ q = p' ++ a :: b :: (q' ++ q) := by simp
      have e2 : (p' ++ b :: a :: q') ++ q = p' ++ b :: a :: (q' ++ q) := by simp
      rw [e1, e2]
      exact TraceStep.swap p' (q' ++ q) a b hab
  | refl x => exact R_refl I _
  | symm x y _ ih => exact R_symm ih
  | trans x y z _ _ ih1 ih2 => exact R_trans ih1 ih2

theorem R_comm_all {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (L : List (Fin N))
    (h : ∀ c ∈ L, I c a = true) : R I (L ++ [a]) (a :: L) := by
  induction L with
  | nil => exact R_refl I _
  | cons c L ih =>
    have h1 : R I (c :: (L ++ [a])) (c :: a :: L) :=
      R_left [c] (ih (fun x hx => h x (by simp [hx])))
    have h2 : R I (c :: a :: L) (a :: c :: L) :=
      Relation.EqvGen.rel _ _ (TraceStep.swap [] L c a (h c (by simp)))
    exact R_trans h1 h2

theorem R_ins {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (C : List (Fin N))
    (h : ∀ c ∈ C, I c a = true) : R I (ins a C) (C ++ [a]) := by
  induction C with
  | nil => exact R_refl I _
  | cons x l ih =>
    simp only [ins]
    split_ifs
    · exact R_symm (R_comm_all I a (x :: l) h)
    · exact R_left [x] (ih (fun c hc => h c (by simp [hc])))

theorem R_app {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (ws : List (List (Fin N))) :
    R I (app I a ws).flatten (ws.flatten ++ [a]) := by
  induction ws with
  | nil => simp [app]; exact R_refl I _
  | cons C rest ih =>
    simp only [app]
    split_ifs with hb
    · simp only [List.flatten_cons, List.append_assoc]
      exact R_left C ih
    · have hc := blkB_false I a _ hb
      simp only [List.flatten_cons, List.mem_append] at hc
      simp only [List.flatten_cons, List.append_assoc]
      have h1 : R I (ins a C ++ rest.flatten) ((C ++ [a]) ++ rest.flatten) :=
        R_right _ (R_ins I a C (fun c hc' => hc c (Or.inl hc')))
      have h2 : R I (C ++ (a :: rest.flatten)) (C ++ (rest.flatten ++ [a])) :=
        R_left C (R_symm (R_comm_all I a rest.flatten (fun c hc' => hc c (Or.inr hc'))))
      have e : (C ++ [a]) ++ rest.flatten = C ++ (a :: rest.flatten) := by simp
      rw [e] at h1
      exact R_trans h1 h2

theorem R_nf {N : Nat} (I : Fin N → Fin N → Bool) (w : List (Fin N)) :
    R I (nf I w).flatten w := by
  induction w using List.reverseRecOn with
  | nil => simp [nf]; exact R_refl I _
  | append_singleton w a ih =>
    rw [nf_snoc]
    exact R_trans (R_app I a _) (R_right [a] ih)

theorem foata_cons {N : Nat} (I : Fin N → Fin N → Bool) (C : List (Fin N))
    (rest : List (List (Fin N))) :
    IsFoataWord I (C :: rest) ↔
      C ≠ [] ∧ IsClique I C ∧ (∀ C2 ∈ rest.head?, IsBlocked I C C2) ∧ IsFoataWord I rest := by
  cases rest with
  | nil => simp [IsFoataWord]
  | cons C2 r => simp [IsFoataWord]

theorem ins_ne_nil {N : Nat} (a : Fin N) (l : List (Fin N)) : ins a l ≠ [] := by
  cases l with
  | nil => simp [ins]
  | cons x l => simp only [ins]; split_ifs <;> simp

theorem isClique_ins {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (a : Fin N)
    (C : List (Fin N)) (hC : IsClique I C) (h : ∀ c ∈ C, I c a = true) :
    IsClique I (ins a C) := by
  induction C with
  | nil => simp [ins, IsClique]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := hC
    have hxa : I x a = true := h x (by simp)
    have hne : x.val ≠ a.val := by
      intro e
      have : x = a := Fin.ext e
      subst this
      rw [hI.1 x] at hxa; exact absurd hxa (by simp)
    simp only [ins]
    split_ifs with hlt
    · refine ⟨?_, h1, h2⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨hlt, by rw [hI.2]; exact hxa⟩
      · exact ⟨by have := (h1 b hb).1; omega, by rw [hI.2]; exact h b (by simp [hb])⟩
    · refine ⟨?_, ih h2 (fun c hc => h c (by simp [hc]))⟩
      intro b hb
      rw [mem_ins] at hb
      rcases hb with rfl | hb
      · exact ⟨by omega, hxa⟩
      · exact h1 b hb

theorem foata_app {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (a : Fin N)
    (ws : List (List (Fin N))) (h : IsFoataWord I ws) : IsFoataWord I (app I a ws) := by
  induction ws with
  | nil => simp [app, IsFoataWord, IsClique]
  | cons C rest ih =>
    rw [foata_cons] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [app]
    split_ifs with hb
    · rw [foata_cons]
      refine ⟨h1, h2, ?_, ih h4⟩
      cases rest with
      | nil =>
        intro C2 hC2
        simp [app] at hC2
        subst hC2
        intro b hb'
        simp at hb'
        subst hb'
        rw [blkB_iff] at hb
        simpa using hb
      | cons C2 r =>
        intro C3 hC3
        have h3' : IsBlocked I C C2 := h3 C2 (by simp)
        simp only [app] at hC3
        split_ifs at hC3 with hb2
        · simp at hC3; subst hC3; exact h3'
        · simp at hC3; subst hC3
          intro b hb'
          rw [mem_ins] at hb'
          rcases hb' with rfl | hb'
          · rw [blkB_iff] at hb
            obtain ⟨c, hc, hcb⟩ := hb
            simp only [List.flatten_cons, List.mem_append] at hc
            rcases hc with hc | hc
            · exact ⟨c, hc, hcb⟩
            · have := blkB_false I b _ hb2 c (by simpa using hc)
              rw [this] at hcb; exact absurd hcb (by simp)
          · exact h3' b hb'
    · have hc := blkB_false I a _ hb
      simp only [List.flatten_cons, List.mem_append] at hc
      rw [foata_cons]
      refine ⟨ins_ne_nil a C, isClique_ins I hI a C h2 (fun c hc' => hc c (Or.inl hc')), ?_, h4⟩
      intro C2 hC2 b hb'
      obtain ⟨c, hc1, hc2⟩ := h3 C2 hC2 b hb'
      exact ⟨c, (mem_ins a c C).2 (Or.inr hc1), hc2⟩

theorem foata_nf {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (w : List (Fin N)) :
    IsFoataWord I (nf I w) := by
  induction w using List.reverseRecOn with
  | nil => simp [nf, IsFoataWord]
  | append_singleton w a ih =>
    rw [nf_snoc]
    exact foata_app I hI a _ ih

theorem ins_append {N : Nat} (a : Fin N) (D : List (Fin N)) (h : ∀ d ∈ D, d.val < a.val) :
    ins a D = D ++ [a] := by
  induction D with
  | nil => rfl
  | cons x l ih =>
    have := h x (by simp)
    simp only [ins]
    rw [if_neg (by omega), ih (fun d hd => h d (by simp [hd]))]
    rfl

theorem blkB_of_last {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N)
    (ws : List (List (Fin N)))
    (h : ∀ pre L, ws = pre ++ [L] → ∃ c ∈ L, I c a = false) (hne : ws ≠ []) :
    blkB I a ws = true := by
  rcases List.eq_nil_or_concat ws with h0 | ⟨pre, L, h1⟩
  · exact absurd h0 hne
  · rw [List.concat_eq_append] at h1
    subst h1
    obtain ⟨c, hc, hca⟩ := h pre L rfl
    rw [blkB_iff]
    exact ⟨c, by simp [hc], hca⟩

theorem app_new {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (ws : List (List (Fin N)))
    (h : ∀ pre L, ws = pre ++ [L] → ∃ c ∈ L, I c a = false) :
    app I a ws = ws ++ [[a]] := by
  induction ws with
  | nil => rfl
  | cons C rest ih =>
    simp only [app]
    rw [if_pos (blkB_of_last I a _ h (by simp))]
    rw [ih (fun pre L e => h (C :: pre) L (by simp [e]))]
    rfl

theorem app_same {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) (ws : List (List (Fin N)))
    (D : List (Fin N))
    (h : ∀ pre L, ws = pre ++ [L] → ∃ c ∈ L, I c a = false)
    (hD : ∀ d ∈ D, I d a = true ∧ d.val < a.val) :
    app I a (ws ++ [D]) = ws ++ [D ++ [a]] := by
  induction ws with
  | nil =>
    have hb : blkB I a [D] = false := by
      rw [Bool.eq_false_iff]
      intro hb
      rw [blkB_iff] at hb
      obtain ⟨c, hc, hca⟩ := hb
      simp at hc
      rw [(hD c hc).1] at hca; exact absurd hca (by simp)
    simp only [List.nil_append, app, hb]
    rw [ins_append a D (fun d hd => (hD d hd).2)]
    simp
  | cons C rest ih =>
    have hb : blkB I a (C :: (rest ++ [D])) = true := by
      have := blkB_of_last I a _ h (by simp)
      rw [blkB_iff] at this ⊢
      obtain ⟨c, hc, hca⟩ := this
      refine ⟨c, ?_, hca⟩
      simp only [List.flatten_cons, List.mem_append, List.flatten_append] at hc ⊢
      tauto
    simp only [List.cons_append, app, hb, if_true]
    rw [ih (fun pre L e => h (C :: pre) L (by simp [e]))]

theorem foldl_block {N : Nat} (I : Fin N → Fin N → Bool) (ws : List (List (Fin N)))
    (E : List (Fin N)) : ∀ (D : List (Fin N)),
    (∀ e ∈ E, ∀ pre L, ws = pre ++ [L] → ∃ c ∈ L, I c e = false) →
    IsClique I (D ++ E) →
    E.foldl (fun ws a => app I a ws) (ws ++ [D]) = ws ++ [D ++ E] := by
  induction E with
  | nil => intro D _ _; simp
  | cons e E ih =>
    intro D h hcl
    simp only [List.foldl_cons]
    have hcl' := hcl
    rw [isClique_iff, List.pairwise_append] at hcl'
    rw [app_same I e ws D (h e (by simp)) (fun d hd => by
      have := hcl'.2.2 d hd e (by simp)
      exact ⟨this.2, this.1⟩)]
    rw [ih (D ++ [e]) (fun x hx => h x (by simp [hx])) (by simpa using hcl)]
    simp

theorem foldl_block0 {N : Nat} (I : Fin N → Fin N → Bool) (ws : List (List (Fin N)))
    (C : List (Fin N)) (hne : C ≠ [])
    (h : ∀ e ∈ C, ∀ pre L, ws = pre ++ [L] → ∃ c ∈ L, I c e = false)
    (hcl : IsClique I C) :
    C.foldl (fun ws a => app I a ws) ws = ws ++ [C] := by
  cases C with
  | nil => exact absurd rfl hne
  | cons c E =>
    simp only [List.foldl_cons]
    rw [app_new I c ws (h c (by simp))]
    exact foldl_block I ws E [c] (fun x hx => h x (by simp [hx])) (by simpa using hcl)

theorem foata_mid {N : Nat} (I : Fin N → Fin N → Bool) (pre : List (List (Fin N)))
    (C : List (Fin N)) (r : List (List (Fin N))) (h : IsFoataWord I (pre ++ C :: r)) :
    C ≠ [] ∧ IsClique I C ∧ ∀ pre' L, pre = pre' ++ [L] → IsBlocked I L C := by
  induction pre with
  | nil =>
    rw [List.nil_append, foata_cons] at h
    exact ⟨h.1, h.2.1, fun pre' L e => by simp at e⟩
  | cons P pre ih =>
    rw [List.cons_append, foata_cons] at h
    obtain ⟨-, -, h3, h4⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih h4
    refine ⟨i1, i2, ?_⟩
    intro pre' L e
    cases pre' with
    | nil =>
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact h3 C (by simp)
    | cons P' pre2 =>
      simp at e
      exact i3 pre2 L e.2

theorem nf_flatten_aux {N : Nat} (I : Fin N → Fin N → Bool) (r : List (List (Fin N))) :
    ∀ pre : List (List (Fin N)), IsFoataWord I (pre ++ r) →
    r.flatten.foldl (fun ws a => app I a ws) pre = pre ++ r := by
  induction r with
  | nil => intro pre _; simp
  | cons C r ih =>
    intro pre h
    obtain ⟨h1, h2, h3⟩ := foata_mid I pre C r h
    simp only [List.flatten_cons, List.foldl_append]
    rw [foldl_block0 I pre C h1 (fun e he pre' L hp => h3 pre' L hp e he) h2]
    rw [ih (pre ++ [C]) (by simpa using h)]
    simp

theorem nf_flatten {N : Nat} (I : Fin N → Fin N → Bool) (ws : List (List (Fin N)))
    (h : IsFoataWord I ws) : nf I ws.flatten = ws := by
  have := nf_flatten_aux I ws [] (by simpa using h)
  simpa [nf] using this

theorem nf_of_quot {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (u v : List (Fin N))
    (h : Quot.mk (TraceStep I) u = Quot.mk (TraceStep I) v) : nf I u = nf I v := by
  have hl : ∀ a b, TraceStep I a b → nf I a = nf I b := by
    intro a b hab
    cases hab with
    | swap p q x y hxy => exact nf_swap I hI p q x y hxy
  exact congrArg (Quot.lift (nf I) hl) h

theorem quot_of_R {N : Nat} (I : Fin N → Fin N → Bool) (u v : List (Fin N)) (h : R I u v) :
    Quot.mk (TraceStep I) u = Quot.mk (TraceStep I) v := Quot.eq.2 h

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem aux_zero {N : Nat} (I : Fin N → Fin N → Bool) (prev : List (Fin N)) :
    foataWordsAux I prev 0 = [[]] := by
  rw [foataWordsAux]

theorem aux_succ {N : Nat} (I : Fin N → Fin N → Bool) (prev : List (Fin N)) (k : Nat) :
    foataWordsAux I prev (k+1) = (List.range (k + 1)).flatMap (fun j =>
      ((cliquesOfSize I (j+1)).filter (fun C => prev.isEmpty || isBlockedBool I prev C)).flatMap
        (fun C => (foataWordsAux I C (k - j)).map (C :: ·))) := by
  rw [foataWordsAux]

theorem isBlockedBool_iff {N : Nat} (I : Fin N → Fin N → Bool) (C1 C2 : List (Fin N)) :
    isBlockedBool I C1 C2 = true ↔ IsBlocked I C1 C2 := by
  simp [isBlockedBool, IsBlocked]

theorem mem_aux {N : Nat} (I : Fin N → Fin N → Bool) : ∀ (k : Nat) (prev : List (Fin N))
    (ws : List (List (Fin N))),
    ws ∈ foataWordsAux I prev k ↔ IsFoataWord I ws ∧ ws.flatten.length = k ∧
      (prev = [] ∨ ∀ C ∈ ws.head?, IsBlocked I prev C) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro prev ws
    cases k with
    | zero =>
      rw [aux_zero]
      constructor
      · intro h
        simp at h
        subst h
        simp [IsFoataWord]
      · rintro ⟨h1, h2, -⟩
        cases ws with
        | nil => simp
        | cons C rest =>
          rw [foata_cons] at h1
          have : C.length = 0 := by simp at h2; rw [h2.1]; rfl
          exact absurd (List.length_eq_zero_iff.1 this) h1.1
    | succ k =>
      rw [aux_succ]
      simp only [List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
        mem_cliquesOfSize, Bool.or_eq_true, List.isEmpty_iff, isBlockedBool_iff]
      constructor
      · rintro ⟨j, hj, C, ⟨⟨hC1, hC2⟩, hC3⟩, ws', hws', rfl⟩
        rw [ih (k - j) (by omega)] at hws'
        obtain ⟨g1, g2, g3⟩ := hws'
        have hCne : C ≠ [] := by
          intro e; rw [e] at hC2; simp at hC2
        refine ⟨?_, ?_, ?_⟩
        · rw [foata_cons]
          refine ⟨hCne, hC1, ?_, g1⟩
          rcases g3 with g3 | g3
          · exact absurd g3 hCne
          · exact g3
        · simp only [List.flatten_cons, List.length_append]
          omega
        · rcases hC3 with h | h
          · exact Or.inl h
          · right
            intro C' hC'
            simp at hC'
            subst hC'
            exact h
      · rintro ⟨h1, h2, h3⟩
        cases ws with
        | nil => simp at h2
        | cons C rest =>
          rw [foata_cons] at h1
          obtain ⟨f1, f2, f3, f4⟩ := h1
          have hlen : 0 < C.length := List.length_pos_iff.2 f1
          simp only [List.flatten_cons, List.length_append] at h2
          refine ⟨C.length - 1, by omega, C, ⟨⟨f2, by omega⟩, ?_⟩, rest, ?_, rfl⟩
          · rcases h3 with h | h
            · exact Or.inl h
            · exact Or.inr (h C (by simp))
          · rw [ih (k - (C.length - 1)) (by omega)]
            exact ⟨f4, by omega, Or.inr f3⟩

theorem nodup_aux {N : Nat} (I : Fin N → Fin N → Bool) : ∀ (k : Nat) (prev : List (Fin N)),
    (foataWordsAux I prev k).Nodup := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro prev
    cases k with
    | zero => rw [aux_zero]; simp
    | succ k =>
      rw [aux_succ, List.nodup_flatMap]
      constructor
      · intro j hj
        rw [List.mem_range] at hj
        rw [List.nodup_flatMap]
        constructor
        · intro C _
          apply List.Nodup.map
          · intro x y hxy
            simpa using hxy
          · exact ih (k - j) (by omega) C
        · have hnd : ((cliquesOfSize I (j+1)).filter
              (fun C => prev.isEmpty || isBlockedBool I prev C)).Nodup :=
            (nodup_cliquesOfSize I (j+1)).filter _
          refine List.Pairwise.imp ?_ hnd
          intro C C' hne x hx hy
          simp only [List.mem_map] at hx hy
          obtain ⟨w1, -, rfl⟩ := hx
          obtain ⟨w2, -, e⟩ := hy
          simp at e
          exact hne e.1.symm
      · refine List.Pairwise.imp ?_ (List.nodup_range (n := k + 1))
        intro j j' hne x hx hy
        simp only [List.mem_flatMap, List.mem_filter, List.mem_map, mem_cliquesOfSize] at hx hy
        obtain ⟨C, ⟨⟨-, hC⟩, -⟩, w1, -, rfl⟩ := hx
        obtain ⟨C', ⟨⟨-, hC'⟩, -⟩, w2, -, e⟩ := hy
        simp at e
        rw [e.1] at hC'
        omega

theorem mem_foataWordsOfLen {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat)
    (ws : List (List (Fin N))) :
    ws ∈ foataWordsOfLen I k ↔ IsFoataWord I ws ∧ ws.flatten.length = k := by
  unfold foataWordsOfLen
  rw [mem_aux]
  simp

theorem part1_enum {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (k : Nat) :
    (foataWordsOfLen I k).Nodup ∧
        (∀ ws : List (List (Fin N)),
          ws ∈ foataWordsOfLen I k ↔ IsFoataWord I ws ∧ ws.flatten.length = k) ∧
        (∀ t : Trace I, traceLen t = k →
          ∃ ws ∈ foataWordsOfLen I k, Quot.mk (TraceStep I) ws.flatten = t) ∧
        (∀ ws₁ ∈ foataWordsOfLen I k, ∀ ws₂ ∈ foataWordsOfLen I k,
          Quot.mk (TraceStep I) ws₁.flatten = Quot.mk (TraceStep I) ws₂.flatten → ws₁ = ws₂) := by
  refine ⟨nodup_aux I k [], mem_foataWordsOfLen I k, ?_, ?_⟩
  · intro t
    induction t using Quot.ind with
    | _ w =>
      intro hk
      have hq := quot_of_R I _ _ (R_nf I w)
      refine ⟨nf I w, ?_, hq⟩
      rw [mem_foataWordsOfLen]
      refine ⟨foata_nf I hI w, ?_⟩
      have := congrArg traceLen hq
      rw [hk] at this
      exact this
  · intro ws₁ h1 ws₂ h2 h
    rw [mem_foataWordsOfLen] at h1 h2
    have := nf_of_quot I hI _ _ h
    rw [nf_flatten I ws₁ h1.1, nf_flatten I ws₂ h2.1] at this
    exact this

theorem exists_foata {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (w : List (Fin N)) :
    ∃ ws ∈ foataWordsOfLen I w.length, Quot.mk (TraceStep I) ws.flatten = Quot.mk (TraceStep I) w :=
  (part1_enum I hI w.length).2.2.1 (Quot.mk _ w) rfl

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

def K {N : Nat} (I : Fin N → Fin N → Bool) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → I a b = true)

def Comm {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun b => ∀ a ∈ S, I a b = true)

theorem mem_K {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) :
    S ∈ K I ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → I a b = true := by simp [K]

theorem mem_Comm {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) (b : Fin N) :
    b ∈ Comm I S ↔ ∀ a ∈ S, I a b = true := by simp [Comm]

theorem empty_mem_K {N : Nat} (I : Fin N → Fin N → Bool) : (∅ : Finset (Fin N)) ∈ K I := by
  simp [mem_K]

theorem disj_Comm {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (S T : Finset (Fin N))
    (hT : T ⊆ Comm I S) : Disjoint S T := by
  rw [Finset.disjoint_left]
  intro a ha haT
  have := (mem_Comm I S a).1 (hT haT) a ha
  rw [hI.1 a] at this
  exact absurd this (by simp)

theorem sum_T {N : Nat} {A : Type} [AddCommMonoid A] (I : Fin N → Fin N → Bool) (hI : IsIndep I)
    (S : Finset (Fin N)) (hS : S ∈ K I) (g : ℕ → A) :
    ∑ T ∈ (K I).filter (fun T => T ⊆ Comm I S), g T.card =
      ∑ E ∈ (K I).filter (fun E => S ⊆ E), g (E.card - S.card) := by
  apply Finset.sum_nbij' (fun T => S ∪ T) (fun E => E \ S)
  · intro T hT
    simp only [Finset.mem_filter, mem_K] at hT ⊢
    rw [mem_K] at hS
    refine ⟨?_, Finset.subset_union_left⟩
    intro a ha b hb hab
    rw [Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hS a ha b hb hab
    · exact (mem_Comm I S b).1 (hT.2 hb) a ha
    · rw [hI.2]; exact (mem_Comm I S a).1 (hT.2 ha) b hb
    · exact hT.1 a ha b hb hab
  · intro E hE
    simp only [Finset.mem_filter, mem_K] at hE ⊢
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_sdiff] at ha hb
      exact hE.1 a ha.1 b hb.1 hab
    · intro b hb
      rw [Finset.mem_sdiff] at hb
      rw [mem_Comm]
      intro a ha
      exact hE.1 a (hE.2 ha) b hb.1 (by rintro rfl; exact hb.2 ha)
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.union_sdiff_cancel_left (disj_Comm I hI S T hT.2)
  · intro E hE
    simp only [Finset.mem_filter] at hE
    exact Finset.union_sdiff_of_subset hE.2
  · intro T hT
    simp only [Finset.mem_filter] at hT
    rw [Finset.card_union_of_disjoint (disj_Comm I hI S T hT.2)]
    simp

theorem key {N : Nat} {A : Type} [CommRing A] (x : A) (I : Fin N → Fin N → Bool)
    (hI : IsIndep I) (Z : Finset (Fin N)) :
    ∑ S ∈ (K I).filter (fun S => S ⊆ Z),
        x ^ S.card * (∑ T ∈ (K I).filter (fun T => T ⊆ Comm I S), (-x) ^ T.card) =
      ∑ E ∈ K I, if E ∩ Z = ∅ then (-x) ^ E.card else 0 := by
  have h1 : ∑ S ∈ (K I).filter (fun S => S ⊆ Z),
        x ^ S.card * (∑ T ∈ (K I).filter (fun T => T ⊆ Comm I S), (-x) ^ T.card) =
      ∑ S ∈ (K I).filter (fun S => S ⊆ Z), ∑ E ∈ (K I).filter (fun E => S ⊆ E),
        x ^ S.card * (-x) ^ (E.card - S.card) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [sum_T I hI S hS.1 (fun n => (-x) ^ n), Finset.mul_sum]
  rw [h1, Finset.sum_comm' (s' := fun E => (E ∩ Z).powerset) (t' := K I)]
  · apply Finset.sum_congr rfl
    intro E hE
    have h2 : ∀ S ∈ (E ∩ Z).powerset, x ^ S.card * (-x) ^ (E.card - S.card) =
        (-x) ^ E.card * (((-1 : ℤ) ^ S.card : ℤ) : A) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hle : S.card ≤ E.card :=
        Finset.card_le_card (hS.trans Finset.inter_subset_left)
      have e1 : (-x) ^ E.card = (-x) ^ S.card * (-x) ^ (E.card - S.card) := by
        rw [← pow_add]; congr 1; omega
      have e2 : x ^ S.card = (-x) ^ S.card * (-1) ^ S.card := by
        rw [← mul_pow]; simp
      rw [e1, e2]; push_cast; ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Int.cast_sum,
      Finset.sum_powerset_neg_one_pow_card]
    split_ifs <;> simp
  · intro S E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff, mem_K]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      exact ⟨⟨h4, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨fun a ha b hb hab => h3 a (h1 ha) b (h1 hb) hab, h2⟩, h3, h1⟩

open PowerSeries in
noncomputable def mm {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) : PowerSeries ℤ :=
  ∑ T ∈ (K I).filter (fun T => T ⊆ Comm I S), (-(PowerSeries.X : PowerSeries ℤ)) ^ T.card

theorem mm_empty {N : Nat} (I : Fin N → Fin N → Bool) :
    mm I ∅ = ∑ E ∈ K I, (-(PowerSeries.X : PowerSeries ℤ)) ^ E.card := by
  unfold mm
  congr 1
  apply Finset.filter_true_of_mem
  intro T _ b _
  simp [mem_Comm]

theorem kA {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) :
    ∑ S ∈ (K I).filter (fun S => S ≠ ∅), (PowerSeries.X : PowerSeries ℤ) ^ S.card * mm I S =
      1 - mm I ∅ := by
  have h := key (PowerSeries.X : PowerSeries ℤ) I hI Finset.univ
  have e1 : (K I).filter (fun S => S ⊆ Finset.univ) = K I :=
    Finset.filter_true_of_mem (fun S _ => Finset.subset_univ S)
  rw [e1] at h
  have e2 : ∑ E ∈ K I, (if E ∩ Finset.univ = ∅ then (-(PowerSeries.X : PowerSeries ℤ)) ^ E.card
      else 0) = 1 := by
    simp only [Finset.inter_univ]
    rw [Finset.sum_ite_eq' (K I) ∅ (fun E => (-(PowerSeries.X : PowerSeries ℤ)) ^ E.card)]
    simp [empty_mem_K]
  rw [e2] at h
  rw [Finset.filter_ne', ← h, ← Finset.add_sum_erase (K I) _ (empty_mem_K I)]
  simp [mm]

theorem kB {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (P : Finset (Fin N)) :
    ∑ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
      (PowerSeries.X : PowerSeries ℤ) ^ S.card * mm I S = mm I P - mm I ∅ := by
  have h := key (PowerSeries.X : PowerSeries ℤ) I hI (Comm I P)ᶜ
  have e2 : ∑ E ∈ K I, (if E ∩ (Comm I P)ᶜ = ∅ then (-(PowerSeries.X : PowerSeries ℤ)) ^ E.card
      else 0) = mm I P := by
    unfold mm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro E _
    have : E ∩ (Comm I P)ᶜ = ∅ ↔ E ⊆ Comm I P := by
      rw [← Finset.sdiff_eq_inter_compl, Finset.sdiff_eq_empty_iff_subset]
    simp only [this]
  rw [e2] at h
  have hmem : (∅ : Finset (Fin N)) ∈ (K I).filter (fun S => S ⊆ (Comm I P)ᶜ) := by
    simp [empty_mem_K]
  rw [Finset.filter_ne', ← h, ← Finset.add_sum_erase _ _ hmem]
  simp [mm]

theorem cf_abstract {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (F : PowerSeries ℤ)
    (f : Finset (Fin N) → PowerSeries ℤ)
    (H1 : F = 1 + ∑ S ∈ (K I).filter (fun S => S ≠ ∅),
      (PowerSeries.X : PowerSeries ℤ) ^ S.card * f S)
    (H2 : ∀ P ∈ K I, P ≠ ∅ → f P = 1 +
      ∑ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
        (PowerSeries.X : PowerSeries ℤ) ^ S.card * f S) :
    (∑ E ∈ K I, (-(PowerSeries.X : PowerSeries ℤ)) ^ E.card) * F = 1 := by
  have hshift : ∀ (n : ℕ) (S : Finset (Fin N)) (g h : PowerSeries ℤ), S ≠ ∅ →
      (∀ m < n, PowerSeries.coeff m g = PowerSeries.coeff m h) →
      PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ S.card * g) =
        PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ S.card * h) := by
    intro n S g h hS hgh
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · exact hgh _ (by
        have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS); omega)
    · rfl
  have main : ∀ n : ℕ, (∀ P ∈ K I, P ≠ ∅ →
      PowerSeries.coeff n (f P) = PowerSeries.coeff n (mm I P * F)) ∧
      PowerSeries.coeff n (mm I ∅ * F) = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hF : PowerSeries.coeff n (mm I ∅ * F) = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
        have e1 : PowerSeries.coeff n F = PowerSeries.coeff n
            (1 + ∑ S ∈ (K I).filter (fun S => S ≠ ∅),
              (PowerSeries.X : PowerSeries ℤ) ^ S.card * (mm I S * F)) := by
          conv_lhs => rw [H1]
          simp only [map_add, map_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro S hS
          simp only [Finset.mem_filter] at hS
          exact hshift n S _ _ hS.2 (fun m hm => (ih m hm).1 S hS.1 hS.2)
        have e2 : (1 : PowerSeries ℤ) + ∑ S ∈ (K I).filter (fun S => S ≠ ∅),
              (PowerSeries.X : PowerSeries ℤ) ^ S.card * (mm I S * F) =
            1 + F - mm I ∅ * F := by
          have : ∑ S ∈ (K I).filter (fun S => S ≠ ∅),
              (PowerSeries.X : PowerSeries ℤ) ^ S.card * (mm I S * F) = (1 - mm I ∅) * F := by
            rw [← kA I hI, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro S _; ring
          rw [this]; ring
        rw [e2] at e1
        simp only [map_add, map_sub] at e1
        linarith
      refine ⟨?_, hF⟩
      intro P hP hPne
      have e1 : PowerSeries.coeff n (f P) = PowerSeries.coeff n
          (1 + ∑ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
            (PowerSeries.X : PowerSeries ℤ) ^ S.card * (mm I S * F)) := by
        conv_lhs => rw [H2 P hP hPne]
        simp only [map_add, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro S hS
        simp only [Finset.mem_filter] at hS
        exact hshift n S _ _ hS.2 (fun m hm => (ih m hm).1 S hS.1.1 hS.2)
      have e2 : (1 : PowerSeries ℤ) +
          ∑ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
            (PowerSeries.X : PowerSeries ℤ) ^ S.card * (mm I S * F) =
          1 + mm I P * F - mm I ∅ * F := by
        have : ∑ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
            (PowerSeries.X : PowerSeries ℤ) ^ S.card * (mm I S * F) =
            (mm I P - mm I ∅) * F := by
          rw [← kB I hI P, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _; ring
        rw [this]; ring
      rw [e2] at e1
      simp only [map_add, map_sub] at e1
      linarith
  rw [← mm_empty]
  ext n
  exact (main n).2

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem clique_sortedLT {N : Nat} (I : Fin N → Fin N → Bool) (c : List (Fin N))
    (h : IsClique I c) : c.SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  rw [isClique_iff] at h
  exact h.imp (fun hab => Fin.lt_def.2 hab.1)

theorem clique_toFinset_mem {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I)
    (c : List (Fin N)) (h : IsClique I c) : c.toFinset ∈ K I := by
  rw [mem_K]
  rw [isClique_iff] at h
  have h2 : c.Pairwise (fun a b => I a b = true) := h.imp (fun hab => hab.2)
  have : Std.Symm (fun a b : Fin N => I a b = true) := ⟨fun a b hab => by rw [hI.2]; exact hab⟩
  intro a ha b hb hab
  exact h2.forall (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab

theorem sort_clique {N : Nat} (I : Fin N → Fin N → Bool) (c : List (Fin N))
    (h : IsClique I c) : c.toFinset.sort = c := by
  apply List.Subset.antisymm_of_sortedLT
  · intro x hx; simpa using hx
  · intro x hx; simpa using hx
  · exact Finset.sortedLT_sort _
  · exact clique_sortedLT I c h

theorem clique_sort {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) (h : S ∈ K I) :
    IsClique I S.sort := by
  rw [isClique_iff]
  rw [mem_K] at h
  have h1 := List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort S)
  refine List.Pairwise.imp_of_mem ?_ h1
  intro a b ha hb hab
  rw [Finset.mem_sort] at ha hb
  exact ⟨Fin.lt_def.1 hab, h a ha b hb (ne_of_lt hab)⟩

theorem clique_card {N : Nat} (I : Fin N → Fin N → Bool) (c : List (Fin N))
    (h : IsClique I c) : c.toFinset.card = c.length :=
  List.toFinset_card_of_nodup (clique_sortedLT I c h).nodup

theorem lenAux {N : Nat} (I : Fin N → Fin N → Bool) (prev : List (Fin N)) (n : Nat) :
    (foataWordsAux I prev (n+1)).length = ∑ j ∈ Finset.range (n+1),
      ∑ C ∈ ((cliquesOfSize I (j+1)).filter
        (fun C => prev.isEmpty || isBlockedBool I prev C)).toFinset,
        (foataWordsAux I C (n-j)).length := by
  rw [aux_succ, List.length_flatMap, ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [List.length_flatMap, List.sum_toFinset _ ((nodup_cliquesOfSize I (j+1)).filter _)]
  congr 1
  apply List.map_congr_left
  intro C _
  simp

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem bridge {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (prev : List (Fin N))
    (allowed : Finset (Fin N) → Prop) [DecidablePred allowed]
    (hall : ∀ C : List (Fin N), IsClique I C →
      ((prev.isEmpty || isBlockedBool I prev C) = true ↔ allowed C.toFinset)) (n : Nat) :
    ((foataWordsAux I prev (n+1)).length : ℤ) =
      ∑ S ∈ ((K I).filter allowed).filter (fun S => S ≠ ∅),
        if S.card ≤ n+1 then ((foataWordsAux I S.sort (n+1-S.card)).length : ℤ) else 0 := by
  rw [lenAux]
  push_cast
  have hA : ∀ j ∈ Finset.range (n+1),
      ∑ C ∈ ((cliquesOfSize I (j+1)).filter
        (fun C => prev.isEmpty || isBlockedBool I prev C)).toFinset,
        ((foataWordsAux I C (n-j)).length : ℤ) =
      ∑ S ∈ (((K I).filter allowed).filter (fun S => S ≠ ∅)).filter (fun S => S.card = j+1),
        ((foataWordsAux I S.sort (n+1-S.card)).length : ℤ) := by
    intro j _
    apply Finset.sum_nbij' (fun C => C.toFinset) (fun S => S.sort)
    · intro C hC
      simp only [List.mem_toFinset, List.mem_filter, mem_cliquesOfSize] at hC
      obtain ⟨⟨h1, h2⟩, h3⟩ := hC
      simp only [Finset.mem_filter]
      refine ⟨⟨⟨clique_toFinset_mem I hI C h1, (hall C h1).1 h3⟩, ?_⟩,
        by rw [clique_card I C h1, h2]⟩
      intro e
      have := clique_card I C h1
      rw [e] at this
      simp at this
      omega
    · intro S hS
      simp only [Finset.mem_filter] at hS
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hS
      simp only [List.mem_toFinset, List.mem_filter, mem_cliquesOfSize]
      refine ⟨⟨clique_sort I S h1, by rw [Finset.length_sort]; exact h4⟩, ?_⟩
      rw [hall _ (clique_sort I S h1), Finset.sort_toFinset]
      exact h2
    · intro C hC
      simp only [List.mem_toFinset, List.mem_filter, mem_cliquesOfSize] at hC
      exact sort_clique I C hC.1.1
    · intro S _
      exact Finset.sort_toFinset _ _
    · intro C hC
      simp only [List.mem_toFinset, List.mem_filter, mem_cliquesOfSize] at hC
      rw [sort_clique I C hC.1.1, clique_card I C hC.1.1, hC.1.2]
      congr 3
      omega
  rw [Finset.sum_congr rfl hA]
  rw [Finset.sum_comm' (s' := fun S => {S.card - 1})
    (t' := (((K I).filter allowed).filter (fun S => S ≠ ∅)).filter (fun S => S.card ≤ n+1))]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    simp
  · intro j S
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h2.2)
      exact ⟨by omega, h2, by omega⟩

noncomputable def Fser {N : Nat} (I : Fin N → Fin N → Bool) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (foataCount I n : ℤ))

noncomputable def fser {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) :
    PowerSeries ℤ :=
  PowerSeries.mk (fun n => ((foataWordsAux I S.sort n).length : ℤ))

theorem coeff_term {N : Nat} (I : Fin N → Fin N → Bool) (S : Finset (Fin N)) (n : Nat) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ S.card * fser I S) =
      if S.card ≤ n then ((foataWordsAux I S.sort (n - S.card)).length : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [fser]

theorem H1 {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) :
    Fser I = 1 + ∑ S ∈ (K I).filter (fun S => S ≠ ∅),
      (PowerSeries.X : PowerSeries ℤ) ^ S.card * fser I S := by
  ext n
  simp only [map_add, map_sum, coeff_term]
  cases n with
  | zero =>
    have : ∀ S ∈ (K I).filter (fun S => S ≠ ∅),
        (if S.card ≤ 0 then ((foataWordsAux I S.sort (0 - S.card)).length : ℤ) else 0) = 0 := by
      intro S hS
      simp only [Finset.mem_filter] at hS
      rw [if_neg]
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS.2)
      omega
    rw [Finset.sum_congr rfl this]
    simp [Fser, foataCount, foataWordsOfLen, aux_zero]
  | succ n =>
    have := bridge I hI [] (fun _ => True) (by intro C _; simp) n
    simp only [Fser, PowerSeries.coeff_mk, foataCount, foataWordsOfLen, PowerSeries.coeff_one]
    rw [this]
    simp

theorem H2 {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (P : Finset (Fin N))
    (hPne : P ≠ ∅) :
    fser I P = 1 + ∑ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
      (PowerSeries.X : PowerSeries ℤ) ^ S.card * fser I S := by
  ext n
  simp only [map_add, map_sum, coeff_term]
  cases n with
  | zero =>
    have : ∀ S ∈ ((K I).filter (fun S => S ⊆ (Comm I P)ᶜ)).filter (fun S => S ≠ ∅),
        (if S.card ≤ 0 then ((foataWordsAux I S.sort (0 - S.card)).length : ℤ) else 0) = 0 := by
      intro S hS
      simp only [Finset.mem_filter] at hS
      rw [if_neg]
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS.2)
      omega
    rw [Finset.sum_congr rfl this]
    simp [fser, aux_zero]
  | succ n =>
    have := bridge I hI P.sort (fun S => S ⊆ (Comm I P)ᶜ) (by
      intro C _
      rw [Bool.or_eq_true, isBlockedBool_iff]
      constructor
      · rintro (h | h)
        · exfalso
          have h1 : P.sort = [] := by simpa using h
          have h2 := Finset.length_sort (s := P) (r := (· ≤ ·))
          rw [h1] at h2
          exact hPne (Finset.card_eq_zero.1 h2.symm)
        · intro b hb
          rw [Finset.mem_compl, mem_Comm]
          obtain ⟨a, ha, hab⟩ := h b (List.mem_toFinset.1 hb)
          intro hc
          have := hc a (by simpa using ha)
          rw [hab] at this
          exact absurd this (by simp)
      · intro h
        right
        intro b hb
        have := h (List.mem_toFinset.2 hb)
        rw [Finset.mem_compl, mem_Comm] at this
        simp only [not_forall] at this
        obtain ⟨a, ha, hab⟩ := this
        exact ⟨a, by simpa using ha, by simpa using hab⟩) n
    simp only [fser, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [this]
    simp

theorem finSumInt_eq (n : Nat) (f : Nat → Int) : finSumInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => simp [finSumInt, Finset.sum_range_succ, ih]

theorem cnt_eq {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (k : Nat) :
    ((allCliques I).filter (fun c => c.length == k)).length =
      ((K I).filter (fun E => E.card = k)).card := by
  rw [← List.toFinset_card_of_nodup ((nodup_allCliques I).filter _)]
  apply Finset.card_nbij' (fun C => C.toFinset) (fun S => S.sort)
  · intro C hC
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_allCliques,
      beq_iff_eq] at hC
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨clique_toFinset_mem I hI C hC.1, by rw [clique_card I C hC.1, hC.2]⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter] at hS
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_allCliques, beq_iff_eq]
    exact ⟨clique_sort I S hS.1, by rw [Finset.length_sort]; exact hS.2⟩
  · intro C hC
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_allCliques,
      beq_iff_eq] at hC
    exact sort_clique I C hC.1
  · intro S _
    exact Finset.sort_toFinset _ _

theorem cliquePoly_eq {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (k : Nat) :
    cliquePoly I k = ∑ E ∈ (K I).filter (fun E => E.card = k), (-1 : ℤ) ^ E.card := by
  have hs : ∑ E ∈ (K I).filter (fun E => E.card = k), (-1 : ℤ) ^ E.card =
      (((K I).filter (fun E => E.card = k)).card : ℤ) * (-1) ^ k := by
    rw [Finset.sum_congr rfl (fun E hE => by rw [(Finset.mem_filter.1 hE).2]), Finset.sum_const]
    simp
  rw [hs]
  unfold cliquePoly
  dsimp only
  rw [cnt_eq I hI k]
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 h)]; ring
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; ring

theorem main_e {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) :
    fpsMulInt (cliquePoly I) (fun k => (foataCount I k : Int)) = fpsOneInt := by
  funext n
  unfold fpsMulInt
  rw [finSumInt_eq]
  have hcf := cf_abstract I hI (Fser I) (fser I) (H1 I hI) (fun P _ hPne => H2 I hI P hPne)
  have hn := congrArg (PowerSeries.coeff n) hcf
  rw [Finset.sum_mul, map_sum] at hn
  have hterm : ∀ E : Finset (Fin N),
      PowerSeries.coeff n ((-(PowerSeries.X : PowerSeries ℤ)) ^ E.card * Fser I) =
      if E.card ≤ n then (-1 : ℤ) ^ E.card * (foataCount I (n - E.card) : ℤ) else 0 := by
    intro E
    rcases Nat.even_or_odd E.card with h | h
    · rw [Even.neg_pow h, h.neg_one_pow, one_mul, PowerSeries.coeff_X_pow_mul']
      simp [Fser]
    · rw [Odd.neg_pow h, h.neg_one_pow, neg_mul, map_neg, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp [Fser]
  simp only [hterm] at hn
  have hL : ∑ i ∈ Finset.range (n + 1), cliquePoly I i * (foataCount I (n - i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), ∑ E ∈ (K I).filter (fun E => E.card = i),
        (-1 : ℤ) ^ E.card * (foataCount I (n - E.card) : ℤ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [cliquePoly_eq I hI i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro E hE
    rw [(Finset.mem_filter.1 hE).2]
  rw [hL, Finset.sum_comm' (s' := fun E => {E.card}) (t' := (K I).filter (fun E => E.card ≤ n))]
  · rw [Finset.sum_filter]
    simp only [Finset.sum_singleton]
    rw [hn, PowerSeries.coeff_one]
    rfl
  · intro i E
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, by omega⟩

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem evalWord_append {N : Nat} {G : Type} (gen : Fin N → G → G) (p w : List (Fin N)) (x : G) :
    evalWord gen (p ++ w) x = evalWord gen w (evalWord gen p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append, evalWord]; exact ih _

theorem evalWord_quot {N : Nat} {G : Type} (I : Fin N → Fin N → Bool) (gen : Fin N → G → G)
    (hR : RespectsIndep I gen) (w₁ w₂ : List (Fin N))
    (h : Quot.mk (TraceStep I) w₁ = Quot.mk (TraceStep I) w₂) (x : G) :
    evalWord gen w₁ x = evalWord gen w₂ x := by
  have hl : ∀ a b, TraceStep I a b → evalWord gen a = evalWord gen b := by
    intro a b hab
    cases hab with
    | swap p q u v huv =>
      funext y
      rw [evalWord_append, evalWord_append]
      simp only [evalWord]
      rw [hR u v huv]
  exact congrFun (congrArg (Quot.lift (evalWord gen) hl) h) x

theorem cum_eq {N : Nat} (I : Fin N → Fin N → Bool) (D : Nat) :
    cumFoataCount I D = ((List.range (D+1)).flatMap (fun j => foataWordsOfLen I j)).length := by
  induction D with
  | zero => simp [cumFoataCount, foataCount]
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ← ih]
    simp [cumFoataCount, foataCount]

theorem part2 {N : Nat} (I : Fin N → Fin N → Bool) (G : Type) (gen : Fin N → G → G)
    (hI : IsIndep I) (hR : RespectsIndep I gen) :
    (∀ w₁ w₂ : List (Fin N),
        Quot.mk (TraceStep I) w₁ = Quot.mk (TraceStep I) w₂ →
        ∀ x : G, evalWord gen w₁ x = evalWord gen w₂ x) ∧
      (∀ (x₀ : G) (D : Nat) (L : List G),
        L.Nodup →
        (∀ y ∈ L, ∃ w : List (Fin N), w.length ≤ D ∧ evalWord gen w x₀ = y) →
        L.length ≤ cumFoataCount I D) := by
  refine ⟨fun w₁ w₂ h x => evalWord_quot I gen hR w₁ w₂ h x, ?_⟩
  intro x₀ D L hnd hL
  rw [cum_eq]
  have hsub : L ⊆ ((List.range (D+1)).flatMap (fun j => foataWordsOfLen I j)).map
      (fun ws => evalWord gen ws.flatten x₀) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hL y hy
    obtain ⟨ws, hws, hq⟩ := exists_foata I hI w
    rw [List.mem_map]
    refine ⟨ws, ?_, evalWord_quot I gen hR _ _ hq x₀⟩
    rw [List.mem_flatMap]
    exact ⟨w.length, by rw [List.mem_range]; omega, hws⟩
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

theorem part4 :
    ((∀ (n : Nat) (R : Type) [Ring R] (M : Fin n → Fin n → R),
        IsRowCommuting M → IsManinMatrix M) ∧
     (∃ (R : Type) (_ : Ring R) (M : Fin 2 → Fin 2 → R),
        IsManinMatrix M ∧ ¬ IsRowCommuting M) ∧
     (∀ (R : Type) [Ring R] (M : Fin 2 → Fin 2 → R),
        IsManinMatrix M →
        colDet2 M = M 1 1 * M 0 0 - M 0 1 * M 1 0 ∧
        ∀ i j : Fin 2, matMul2 (adj2 M) M i j = if i = j then colDet2 M else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R _ M h
    refine ⟨?_, ?_⟩
    · intro i j k
      by_cases hij : i = j
      · subst hij; rfl
      · exact h i j k k hij
    · intro i j k l
      by_cases hij : i = j
      · subst hij; rfl
      · rw [h i j k l hij, h j i k l (Ne.symm hij)]
        simp
  · refine ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance,
      fun _ k => if k = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0], ?_, ?_⟩
    · refine ⟨fun i j k => rfl, fun i j k l => rfl⟩
    · intro h
      have := h 0 1 0 1 (by decide)
      simp at this
  · intro R _ M h
    obtain ⟨h1, h2⟩ := h
    have e := h2 0 1 0 1
    have c0 := h1 1 0 0
    have c1 := h1 1 0 1
    have hdet : colDet2 M = M 1 1 * M 0 0 - M 0 1 * M 1 0 := by
      unfold colDet2
      have : M 0 0 * M 1 1 - M 1 0 * M 0 1 - (M 1 1 * M 0 0 - M 0 1 * M 1 0) = 0 := by
        have e' := sub_eq_zero.2 e
        rw [← e']; abel
      exact sub_eq_zero.1 this
    refine ⟨hdet, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [matMul2, adj2]
      simp
      rw [hdet]; abel
    · simp only [matMul2, adj2]
      simp
      rw [c1]; abel
    · simp only [matMul2, adj2]
      simp
      rw [c0]; abel
    · simp only [matMul2, adj2]
      simp
      unfold colDet2; abel

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem modfact (n X : ℕ) (hX : X < 2*n) :
    (X < n ∧ X % n = X) ∨ (n ≤ X ∧ X % n = X - n) := by
  rcases Nat.lt_or_ge X n with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · right
    refine ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

def fo (B m v : ℕ) : ℕ := (v + 2*B - m) % (2*B)
def fl (B m v : ℕ) : ℕ := if fo B m v < B then (m + (B - 1 - fo B m v)) % (2*B) else v
def fa (A B m a v : ℕ) : ℕ := if fo B m v < B then A - a else a

theorem fo_spec (B m v : ℕ) (hB : 0 < B) (hm : m < 2*B) (hv : v < 2*B) :
    (m ≤ v ∧ fo B m v = v - m) ∨ (v < m ∧ fo B m v = v + 2*B - m) := by
  unfold fo
  rcases modfact (2*B) (v + 2*B - m) (by omega) with h | h <;> omega

theorem fl_spec (B m v : ℕ) (hB : 0 < B) (hm : m < 2*B) :
    (fo B m v < B ∧ ((m + (B-1-fo B m v) < 2*B ∧ fl B m v = m + (B-1-fo B m v)) ∨
      (2*B ≤ m + (B-1-fo B m v) ∧ fl B m v = m + (B-1-fo B m v) - 2*B))) ∨
    (B ≤ fo B m v ∧ fl B m v = v) := by
  unfold fl
  split_ifs with h
  · rcases modfact (2*B) (m + (B-1-fo B m v)) (by omega) with h' | h' <;> omega
  · omega

theorem fl_lt (B m v : ℕ) (hB : 0 < B) (hm : m < 2*B) (hv : v < 2*B) : fl B m v < 2*B := by
  rcases fl_spec B m v hB hm with h | h <;> omega

theorem fa_spec (A B m a v : ℕ) :
    (fo B m v < B ∧ fa A B m a v = A - a) ∨ (B ≤ fo B m v ∧ fa A B m a v = a) := by
  unfold fa
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem flip_fst (A B : ℕ) (hB : 0 < B) (m : Fin (2*B)) (p : GlobeTile A B) :
    (globeFlip A B hB m p).1.val = fa A B m.val p.1.val p.2.val := by
  by_cases h : (p.2.val + 2*B - m.val) % (2*B) < B <;> simp [globeFlip, fa, fo, h]

theorem flip_snd (A B : ℕ) (hB : 0 < B) (m : Fin (2*B)) (p : GlobeTile A B) :
    (globeFlip A B hB m p).2.val = fl B m.val p.2.val := by
  by_cases h : (p.2.val + 2*B - m.val) % (2*B) < B <;> simp [globeFlip, fl, fo, h]

theorem flip_invol (A B : ℕ) (hB : 0 < B) (m : Fin (2*B)) (p : GlobeTile A B) :
    globeFlip A B hB m (globeFlip A B hB m p) = p := by
  have hm := m.isLt
  have hv := p.2.isLt
  have ha := p.1.isLt
  have s1 := fo_spec B m.val p.2.val hB hm hv
  have s2 := fl_spec B m.val p.2.val hB hm
  have s3 := fl_lt B m.val p.2.val hB hm hv
  have s4 := fo_spec B m.val (fl B m.val p.2.val) hB hm s3
  have s5 := fl_spec B m.val (fl B m.val p.2.val) hB hm
  have s6 := fa_spec A B m.val p.1.val p.2.val
  have s7 := fa_spec A B m.val (fa A B m.val p.1.val p.2.val) (fl B m.val p.2.val)
  apply Prod.ext <;> apply Fin.ext
  · rw [flip_fst, flip_fst, flip_snd]; omega
  · rw [flip_snd, flip_snd]; omega

theorem flip_nontriv (A B : ℕ) (hB : 0 < B) (m : Fin (2*B)) (h : 1 ≤ A ∨ 2 ≤ B) :
    ∃ p, globeFlip A B hB m p ≠ p := by
  refine ⟨(⟨0, by omega⟩, m), ?_⟩
  intro e
  have e1 := congrArg (fun q : GlobeTile A B => q.1.val) e
  have e2 := congrArg (fun q : GlobeTile A B => q.2.val) e
  simp only [flip_fst, flip_snd] at e1 e2
  have hm := m.isLt
  have s1 := fo_spec B m.val m.val hB hm hm
  have s2 := fl_spec B m.val m.val hB hm
  have s6 := fa_spec A B m.val 0 m.val
  omega

theorem fl_of_ge (B m v : ℕ) (h : B ≤ fo B m v) : fl B m v = v := by
  unfold fl; rw [if_neg (by omega)]

theorem fa_of_ge (A B m a v : ℕ) (h : B ≤ fo B m v) : fa A B m a v = a := by
  unfold fa; rw [if_neg (by omega)]

theorem fa_of_lt (A B m a v : ℕ) (h : fo B m v < B) : fa A B m a v = A - a := by
  unfold fa; rw [if_pos h]

theorem factI (B m v : ℕ) (hB : 0 < B) (hm : m < 2*B) (hv : v < 2*B) (h : fo B m v < B) :
    fo B m (fl B m v) < B := by
  have s1 := fo_spec B m v hB hm hv
  have s2 := fl_spec B m v hB hm
  have s3 := fl_lt B m v hB hm hv
  have s4 := fo_spec B m (fl B m v) hB hm s3
  omega

theorem opp (B m m' v : ℕ) (hB : 0 < B) (hm : m < 2*B) (hm' : m' < 2*B) (hv : v < 2*B)
    (hmm : m' = (m + B) % (2*B)) :
    (fo B m v < B ∧ B ≤ fo B m' v) ∨ (B ≤ fo B m v ∧ fo B m' v < B) := by
  have s0 := modfact (2*B) (m + B) (by omega)
  have s1 := fo_spec B m v hB hm hv
  have s1' := fo_spec B m' v hB hm' hv
  omega

theorem comm_l (B m m' v : ℕ) (hB : 0 < B) (hm : m < 2*B) (hm' : m' < 2*B) (hv : v < 2*B)
    (hmm : m' = (m + B) % (2*B)) :
    fl B m (fl B m' v) = fl B m' (fl B m v) ∧
    ∀ A a, fa A B m (fa A B m' a v) (fl B m' v) = fa A B m' (fa A B m a v) (fl B m v) := by
  rcases opp B m m' v hB hm hm' hv hmm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := factI B m v hB hm hv h1
    have h4 := opp B m m' (fl B m v) hB hm hm' (fl_lt B m v hB hm hv) hmm
    have h5 : B ≤ fo B m' (fl B m v) := by omega
    refine ⟨?_, ?_⟩
    · rw [fl_of_ge B m' v h2, fl_of_ge B m' _ h5]
    · intro A a
      rw [fl_of_ge B m' v h2, fa_of_ge A B m' a v h2, fa_of_ge A B m' _ _ h5]
  · have h3 := factI B m' v hB hm' hv h2
    have h4 := opp B m m' (fl B m' v) hB hm hm' (fl_lt B m' v hB hm' hv) hmm
    have h5 : B ≤ fo B m (fl B m' v) := by omega
    refine ⟨?_, ?_⟩
    · rw [fl_of_ge B m v h1, fl_of_ge B m _ h5]
    · intro A a
      rw [fl_of_ge B m v h1, fa_of_ge A B m a v h1, fa_of_ge A B m _ _ h5]

theorem flip_comm (A B : ℕ) (hB : 0 < B) (m m' : Fin (2*B))
    (hmm : m'.val = (m.val + B) % (2*B)) (p : GlobeTile A B) :
    globeFlip A B hB m (globeFlip A B hB m' p) = globeFlip A B hB m' (globeFlip A B hB m p) := by
  have hc := comm_l B m.val m'.val p.2.val hB m.isLt m'.isLt p.2.isLt hmm
  apply Prod.ext <;> apply Fin.ext
  · rw [flip_fst, flip_fst, flip_snd, flip_fst, flip_fst, flip_snd]; exact hc.2 A _
  · rw [flip_snd, flip_snd, flip_snd, flip_snd]; exact hc.1

theorem iter_rot (A B : ℕ) (hB : 0 < B) (k : Fin (A+1)) : ∀ (t : ℕ) (p : GlobeTile A B),
    iterFun (globeRot A B hB k) t p =
      if p.1 = k then (p.1, ⟨(p.2.val + t) % (2*B), Nat.mod_lt _ (by omega)⟩) else p := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [iterFun]
    split_ifs
    · exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt p.2.isLt).symm)
    · rfl
  | succ t ih =>
    intro p
    simp only [iterFun]
    rw [ih]
    by_cases h : p.1 = k
    · have e : globeRot A B hB k p = (p.1, ⟨(p.2.val + 1) % (2*B), Nat.mod_lt _ (by omega)⟩) := by
        simp [globeRot, h]
      rw [e]
      simp only [h, if_true]
      apply Prod.ext
      · rfl
      · apply Fin.ext
        show ((p.2.val + 1) % (2*B) + t) % (2*B) = (p.2.val + (t+1)) % (2*B)
        rw [Nat.mod_add_mod]
        congr 1
        omega
    · have e : globeRot A B hB k p = p := by simp [globeRot, h]
      rw [e]
      simp [h]

theorem rot_comm (A B : ℕ) (hB : 0 < B) (k l : Fin (A+1)) (p : GlobeTile A B) :
    globeRot A B hB k (globeRot A B hB l p) = globeRot A B hB l (globeRot A B hB k p) := by
  by_cases hkl : k = l
  · subst hkl; rfl
  · by_cases h1 : p.1 = k <;> by_cases h2 : p.1 = l
    · exact absurd (h1.symm.trans h2) hkl
    · have : ¬ k = l := hkl
      simp [globeRot, h1, h2, this]
    · have : ¬ l = k := fun e => hkl e.symm
      simp [globeRot, h1, h2, this]
    · simp [globeRot, h1, h2]

theorem part3a (A B : ℕ) (hB : 0 < B) :
    (∀ k : Fin (A + 1),
        (∀ p, iterFun (globeRot A B hB k) (2 * B) p = p) ∧
        (∀ t : Nat, 0 < t → t < 2 * B → ∃ p, iterFun (globeRot A B hB k) t p ≠ p)) ∧
      (∀ k l : Fin (A + 1), ∀ p,
        globeRot A B hB k (globeRot A B hB l p) = globeRot A B hB l (globeRot A B hB k p)) ∧
      (∀ m : Fin (2 * B),
        (∀ p, globeFlip A B hB m (globeFlip A B hB m p) = p) ∧
        ((1 ≤ A ∨ 2 ≤ B) → ∃ p, globeFlip A B hB m p ≠ p) ∧
        (∀ p,
          let m' : Fin (2 * B) := ⟨(m.val + B) % (2 * B), Nat.mod_lt _ (by omega)⟩
          globeFlip A B hB m (globeFlip A B hB m' p) =
            globeFlip A B hB m' (globeFlip A B hB m p))) := by
  refine ⟨?_, rot_comm A B hB, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · intro p
      rw [iter_rot]
      split_ifs
      · apply Prod.ext
        · rfl
        · apply Fin.ext
          show (p.2.val + 2 * B) % (2 * B) = p.2.val
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
      · rfl
    · intro t ht0 ht
      refine ⟨(k, ⟨0, by omega⟩), ?_⟩
      rw [iter_rot]
      simp only [if_true]
      intro e
      have e2 := congrArg (fun q : GlobeTile A B => q.2.val) e
      simp only [Nat.zero_add] at e2
      rw [Nat.mod_eq_of_lt ht] at e2
      omega
  · intro m
    refine ⟨flip_invol A B hB m, flip_nontriv A B hB m, ?_⟩
    intro p
    exact flip_comm A B hB m _ rfl p

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem countP_step {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : k < N)
    (q : List (Fin N) → Bool) :
    (cliquesFrom I k).countP q = (cliquesFrom I (k+1)).countP q +
      (cliquesFrom I (k+1)).countP
        (fun c => q (⟨k,hk⟩ :: c) && c.all (fun b => I ⟨k,hk⟩ b)) := by
  rw [cliquesFrom_lt I k hk, List.countP_append, List.countP_map, List.countP_filter]
  rfl

def T {N : Nat} (I : Fin N → Fin N → Bool) (k n : Nat) : Nat :=
  (cliquesFrom I k).countP (fun c => c.length == n)

def P {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : k < N) (n : Nat) : Nat :=
  (cliquesFrom I (k+1)).countP (fun c => (c.length == n) && c.all (fun b => I ⟨k,hk⟩ b))

theorem T_succ {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : k < N) (n : Nat) :
    T I k (n+1) = T I (k+1) (n+1) + P I k hk n := by
  refine (countP_step I k hk _).trans ?_
  unfold T P
  congr 1
  apply List.countP_congr
  intro c _
  simp

theorem T_zero_step {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : k < N) :
    T I k 0 = T I (k+1) 0 := by
  refine (countP_step I k hk _).trans ?_
  have : (cliquesFrom I (k+1)).countP
      (fun c => (fun c : List (Fin N) => c.length == 0) (⟨k,hk⟩ :: c) &&
        c.all (fun b => I ⟨k,hk⟩ b)) = 0 := by
    rw [List.countP_eq_zero]
    intro c _
    simp
  rw [this]
  rfl

theorem P_zero {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) (hk : k < N) :
    P I k hk 0 = T I (k+1) 0 := by
  unfold T P
  apply List.countP_congr
  intro c _
  cases c <;> simp

theorem T0 {N : Nat} (I : Fin N → Fin N → Bool) : ∀ (d k : Nat), N - k = d → T I k 0 = 1 := by
  intro d
  induction d with
  | zero => intro k hk; simp [T, cliquesFrom_ge I k (by omega)]
  | succ d ih =>
    intro k hk
    rw [T_zero_step I k (by omega)]
    exact ih (k+1) (by omega)

theorem T1 {N : Nat} (I : Fin N → Fin N → Bool) : ∀ (d k : Nat), N - k = d →
    T I k 1 = N - k := by
  intro d
  induction d with
  | zero => intro k hk; simp [T, cliquesFrom_ge I k (by omega)]; omega
  | succ d ih =>
    intro k hk
    rw [T_succ I k (by omega), P_zero, T0 I d (k+1) (by omega), ih (k+1) (by omega)]
    omega

def Rr {N : Nat} (I : Fin N → Fin N → Bool) (A k n : Nat) : Nat :=
  (cliquesFrom I k).countP
    (fun c => c.length == n && c.all (fun b => decide (b.val < A+1)))

theorem rot_filter {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat)
    (R1 : ∀ u v : Fin N, u.val < A+1 → v.val < A+1 → u.val ≠ v.val → I u v = true)
    (R2 : ∀ u v : Fin N, u.val < A+1 → A+1 ≤ v.val → I u v = false)
    (k : Nat) (hkA : k < A+1) (hk : k < N) (c : List (Fin N)) (hc : c ∈ cliquesFrom I (k+1)) :
    c.all (fun b => I ⟨k,hk⟩ b) = c.all (fun b => decide (b.val < A+1)) := by
  have hm := (mem_cliquesFrom I (N-(k+1)) (k+1) rfl c).1 hc
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h b hb
    by_contra hlt
    have := R2 ⟨k,hk⟩ b hkA (by omega)
    rw [h b hb] at this
    exact absurd this (by simp)
  · intro h b hb
    have := hm.2 b hb
    exact R1 ⟨k,hk⟩ b hkA (h b hb) (by show k ≠ b.val; omega)

theorem P_rot {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat)
    (R1 : ∀ u v : Fin N, u.val < A+1 → v.val < A+1 → u.val ≠ v.val → I u v = true)
    (R2 : ∀ u v : Fin N, u.val < A+1 → A+1 ≤ v.val → I u v = false)
    (k : Nat) (hkA : k < A+1) (hk : k < N) (n : Nat) : P I k hk n = Rr I A (k+1) n := by
  unfold P Rr
  apply List.countP_congr
  intro c hc
  rw [rot_filter I A R1 R2 k hkA hk c hc]

theorem Rr_step {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat)
    (R1 : ∀ u v : Fin N, u.val < A+1 → v.val < A+1 → u.val ≠ v.val → I u v = true)
    (R2 : ∀ u v : Fin N, u.val < A+1 → A+1 ≤ v.val → I u v = false)
    (k : Nat) (hkA : k < A+1) (hk : k < N) (n : Nat) :
    Rr I A k (n+1) = Rr I A (k+1) (n+1) + Rr I A (k+1) n := by
  refine (countP_step I k hk _).trans ?_
  unfold Rr
  congr 1
  apply List.countP_congr
  intro c hc
  rw [rot_filter I A R1 R2 k hkA hk c hc]
  simp [hkA, Nat.le_of_lt_succ hkA]

theorem Rr_zero {N : Nat} (I : Fin N → Fin N → Bool) (A k : Nat) : Rr I A k 0 = 1 := by
  have : Rr I A k 0 = T I k 0 := by
    unfold Rr T
    apply List.countP_congr
    intro c _
    cases c <;> simp
  rw [this, T0 I (N-k) k rfl]

theorem Rr_top {N : Nat} (I : Fin N → Fin N → Bool) (A n : Nat) : Rr I A (A+1) (n+1) = 0 := by
  unfold Rr
  rw [List.countP_eq_zero]
  intro c hc h
  have hm := (mem_cliquesFrom I (N-(A+1)) (A+1) rfl c).1 hc
  rw [Bool.and_eq_true] at h
  cases c with
  | nil => simp at h
  | cons b cs =>
    have h1 := (List.all_eq_true.1 h.2) b (by simp)
    have h2 := hm.2 b (by simp)
    simp at h1
    omega

theorem natChoose_zero_right (m : Nat) : natChoose m 0 = 1 := by
  cases m <;> simp [natChoose]

theorem Rr_eq {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat) (hN : A+1 ≤ N)
    (R1 : ∀ u v : Fin N, u.val < A+1 → v.val < A+1 → u.val ≠ v.val → I u v = true)
    (R2 : ∀ u v : Fin N, u.val < A+1 → A+1 ≤ v.val → I u v = false) :
    ∀ (d k : Nat), A+1-k = d → k ≤ A+1 → ∀ n, Rr I A k n = natChoose d n := by
  intro d
  induction d with
  | zero =>
    intro k hk hk2 n
    have : k = A+1 := by omega
    subst this
    cases n with
    | zero => rw [Rr_zero]; simp [natChoose]
    | succ n => rw [Rr_top]; simp [natChoose]
  | succ d ih =>
    intro k hk hk2 n
    cases n with
    | zero => rw [Rr_zero, natChoose_zero_right]
    | succ n =>
      rw [Rr_step I A R1 R2 k (by omega) (by omega), ih (k+1) (by omega) (by omega),
        ih (k+1) (by omega) (by omega)]
      simp [natChoose]
      omega

theorem T_eq {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat) (hN : A+1 ≤ N)
    (R1 : ∀ u v : Fin N, u.val < A+1 → v.val < A+1 → u.val ≠ v.val → I u v = true)
    (R2 : ∀ u v : Fin N, u.val < A+1 → A+1 ≤ v.val → I u v = false) :
    ∀ (d k : Nat), A+1-k = d → k ≤ A+1 → ∀ n,
      T I k n + (if n = 0 then 1 else 0) = natChoose d n + T I (A+1) n := by
  intro d
  induction d with
  | zero =>
    intro k hk hk2 n
    have : k = A+1 := by omega
    subst this
    cases n with
    | zero => simp [natChoose]; omega
    | succ n => simp [natChoose]
  | succ d ih =>
    intro k hk hk2 n
    cases n with
    | zero =>
      rw [T0 I (N-k) k rfl, T0 I (N-(A+1)) (A+1) rfl, natChoose_zero_right]
      simp
    | succ n =>
      have h1 := ih (k+1) (by omega) (by omega) (n+1)
      rw [T_succ I k (by omega), P_rot I A R1 R2 k (by omega) (by omega),
        Rr_eq I A hN R1 R2 d (k+1) (by omega) (by omega)]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_zero] at h1 ⊢
      rw [h1]
      simp [natChoose]
      omega

theorem cliquePoly_T {N : Nat} (I : Fin N → Fin N → Bool) (n : Nat) :
    cliquePoly I n = if n % 2 = 0 then (T I 0 n : Int) else -(T I 0 n : Int) := by
  unfold cliquePoly allCliques T
  rw [List.countP_eq_length_filter]

theorem P_flip0 {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat)
    (F0 : ∀ u v : Fin N, A+1 ≤ u.val → I u v = false)
    (k : Nat) (hkA : A+1 ≤ k) (hk : k < N) (n : Nat) : P I k hk (n+1) = 0 := by
  unfold P
  rw [List.countP_eq_zero]
  intro c _ h
  rw [Bool.and_eq_true] at h
  cases c with
  | nil => simp at h
  | cons b cs =>
    have h1 := (List.all_eq_true.1 h.2) b (by simp)
    rw [F0 ⟨k,hk⟩ b hkA] at h1
    exact absurd h1 (by simp)

theorem Tflip_rot {N : Nat} (I : Fin N → Fin N → Bool) (A : Nat)
    (F0 : ∀ u v : Fin N, A+1 ≤ u.val → I u v = false) :
    ∀ (d k : Nat), N - k = d → A+1 ≤ k → ∀ n, T I k (n+2) = 0 := by
  intro d
  induction d with
  | zero => intro k hk _ n; simp [T, cliquesFrom_ge I k (by omega)]
  | succ d ih =>
    intro k hk hkA n
    rw [T_succ I k (by omega), P_flip0 I A F0 k hkA (by omega), ih (k+1) (by omega) (by omega)]

theorem cliquePoly_rot (A B : Nat) (n : Nat) :
    cliquePoly (globeRotIndep A B) n =
          (if n % 2 = 0 then (natChoose (A + 1) n : Int) else -(natChoose (A + 1) n : Int)) -
          (if n = 1 then (2 * B : Int) else 0) := by
  have R1 : ∀ u v : Fin (A + 1 + 2 * B), u.val < A+1 → v.val < A+1 → u.val ≠ v.val →
      globeRotIndep A B u v = true := by
    intro u v h1 h2 h3
    simp [globeRotIndep, h1, h2, h3]
  have R2 : ∀ u v : Fin (A + 1 + 2 * B), u.val < A+1 → A+1 ≤ v.val →
      globeRotIndep A B u v = false := by
    intro u v h1 h2
    simp [globeRotIndep]
    omega
  have F0 : ∀ u v : Fin (A + 1 + 2 * B), A+1 ≤ u.val → globeRotIndep A B u v = false := by
    intro u v h1
    simp [globeRotIndep]
    omega
  have hT := T_eq (globeRotIndep A B) A (by omega) R1 R2 (A+1) 0 rfl (by omega) n
  rw [cliquePoly_T]
  rcases n with _ | _ | n
  · rw [T0 _ _ 0 rfl, natChoose_zero_right]
    simp
  · have h1 : T (globeRotIndep A B) (A+1) 1 = 2*B := by rw [T1 _ _ (A+1) rfl]; omega
    have h2 : T (globeRotIndep A B) 0 (0+1) = natChoose (A+1) (0+1) + 2*B := by
      rw [h1] at hT
      simpa using hT
    rw [h2]
    push_cast
    simp
    ring
  · rw [Tflip_rot _ A F0 _ (A+1) rfl (le_refl _) n] at hT
    simp only [Nat.succ_ne_zero, if_false, Nat.add_zero] at hT
    rw [hT]
    simp

end OMA.W2663
namespace OMA.W2663
open OMA.S_mo_462618

theorem full_iff (A B : Nat) (a b : Fin (A + 1 + 2 * B)) (ha : A+1 ≤ a.val) :
    globeFullIndep A B a b = true ↔ b.val = A+1 + (a.val - (A+1) + B) % (2*B) := by
  have h1 := a.isLt
  have h2 := b.isLt
  have s := modfact (2*B) (a.val - (A+1) + B) (by omega)
  simp only [globeFullIndep, decide_eq_true_eq]
  omega

theorem P_full1 (A B : Nat) (k : Nat) (hkA : A+1 ≤ k) (hk : k < A + 1 + 2 * B) :
    P (globeFullIndep A B) k hk 1 = if k - (A+1) < B then 1 else 0 := by
  have s := modfact (2*B) (k - (A+1) + B) (by omega)
  split_ifs with hj
  · have hpv : A+1 + (k - (A+1) + B) % (2*B) = k + B := by omega
    have hcong : P (globeFullIndep A B) k hk 1 =
        (cliquesFrom (globeFullIndep A B) (k+1)).count [(⟨k+B, by omega⟩ : Fin (A+1+2*B))] := by
      unfold P List.count
      apply List.countP_congr
      intro c _
      rcases c with _ | ⟨b, _ | ⟨b', cs⟩⟩
      · simp
      · have e1 : (([b].length == 1) &&
            [b].all (fun x => globeFullIndep A B ⟨k,hk⟩ x)) = globeFullIndep A B ⟨k,hk⟩ b := by
          simp
        rw [e1, full_iff A B ⟨k,hk⟩ b hkA]
        show b.val = A+1 + (k - (A+1) + B) % (2*B) ↔ _
        rw [hpv]
        simp [Fin.ext_iff]
      · simp
    rw [hcong]
    apply List.count_eq_one_of_mem (nodup_cliquesFrom _ _ (k+1) rfl)
    rw [mem_cliquesFrom _ _ (k+1) rfl]
    refine ⟨by simp [IsClique], ?_⟩
    intro b hb
    simp at hb
    subst hb
    show k + 1 ≤ k + B
    omega
  · have hpv : A+1 + (k - (A+1) + B) % (2*B) = k - B := by omega
    unfold P
    rw [List.countP_eq_zero]
    intro c hc h
    have hm := (mem_cliquesFrom _ _ (k+1) rfl c).1 hc
    rw [Bool.and_eq_true] at h
    rcases c with _ | ⟨b, cs⟩
    · simp at h
    · have h1 := (List.all_eq_true.1 h.2) b (by simp)
      rw [full_iff A B ⟨k,hk⟩ b hkA] at h1
      have h2 := hm.2 b (by simp)
      have h3 : b.val = A+1 + (k - (A+1) + B) % (2*B) := h1
      omega

theorem P_full2 (A B : Nat) (k : Nat) (hkA : A+1 ≤ k) (hk : k < A + 1 + 2 * B) (n : Nat) :
    P (globeFullIndep A B) k hk (n+2) = 0 := by
  unfold P
  rw [List.countP_eq_zero]
  intro c hc h
  have hm := (mem_cliquesFrom _ _ (k+1) rfl c).1 hc
  rw [Bool.and_eq_true] at h
  rcases c with _ | ⟨b, _ | ⟨b', cs⟩⟩
  · simp at h
  · simp at h
  · have h1 := (List.all_eq_true.1 h.2) b (by simp)
    have h2 := (List.all_eq_true.1 h.2) b' (by simp)
    rw [full_iff A B ⟨k,hk⟩ _ hkA] at h1 h2
    have h3 := (hm.1.1 b' (by simp)).1
    omega

theorem Tfull (A B : Nat) : ∀ (d k : Nat), A + 1 + 2 * B - k = d → A+1 ≤ k →
    T (globeFullIndep A B) k 2 = B - (k - (A+1)) ∧
    ∀ n, T (globeFullIndep A B) k (n+3) = 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    refine ⟨?_, fun n => ?_⟩
    · simp [T, cliquesFrom_ge (globeFullIndep A B) k (by omega)]; omega
    · simp [T, cliquesFrom_ge (globeFullIndep A B) k (by omega)]
  | succ d ih =>
    intro k hk hkA
    obtain ⟨i1, i2⟩ := ih (k+1) (by omega) (by omega)
    refine ⟨?_, fun n => ?_⟩
    · rw [T_succ _ k (by omega), P_full1 A B k hkA (by omega), i1]
      split_ifs <;> omega
    · rw [T_succ _ k (by omega), P_full2 A B k hkA (by omega), i2]

theorem cliquePoly_full (A B : Nat) (n : Nat) :
    cliquePoly (globeFullIndep A B) n =
          (if n % 2 = 0 then (natChoose (A + 1) n : Int) else -(natChoose (A + 1) n : Int)) -
          (if n = 1 then (2 * B : Int) else 0) +
          (if n = 2 then (B : Int) else 0) := by
  have R1 : ∀ u v : Fin (A + 1 + 2 * B), u.val < A+1 → v.val < A+1 → u.val ≠ v.val →
      globeFullIndep A B u v = true := by
    intro u v h1 h2 h3
    simp only [globeFullIndep, decide_eq_true_eq]
    omega
  have R2 : ∀ u v : Fin (A + 1 + 2 * B), u.val < A+1 → A+1 ≤ v.val →
      globeFullIndep A B u v = false := by
    intro u v h1 h2
    simp only [globeFullIndep, decide_eq_false_iff_not]
    omega
  have hT := T_eq (globeFullIndep A B) A (by omega) R1 R2 (A+1) 0 rfl (by omega) n
  obtain ⟨f1, f2⟩ := Tfull A B _ (A+1) rfl (le_refl _)
  rw [cliquePoly_T]
  rcases n with _ | _ | _ | n
  · rw [T0 _ _ 0 rfl, natChoose_zero_right]
    simp
  · have h1 : T (globeFullIndep A B) (A+1) 1 = 2*B := by rw [T1 _ _ (A+1) rfl]; omega
    have h2 : T (globeFullIndep A B) 0 (0+1) = natChoose (A+1) (0+1) + 2*B := by
      rw [h1] at hT
      simpa using hT
    rw [h2]
    push_cast
    simp
    ring
  · have h2 : T (globeFullIndep A B) 0 (0+1+1) = natChoose (A+1) (0+1+1) + B := by
      rw [f1] at hT
      simpa using hT
    rw [h2]
    push_cast
    simp
  · rw [f2 n] at hT
    simp only [Nat.succ_ne_zero, if_false, Nat.add_zero] at hT
    rw [hT]
    simp

theorem indep_rot (A B : Nat) : IsIndep (globeRotIndep A B) := by
  refine ⟨fun a => by simp [globeRotIndep], fun a b => ?_⟩
  simp only [globeRotIndep]
  rw [decide_eq_decide]
  omega

theorem indep_full (A B : Nat) : IsIndep (globeFullIndep A B) := by
  refine ⟨fun a => by simp [globeFullIndep], fun a b => ?_⟩
  have h1 := a.isLt
  have h2 := b.isLt
  simp only [globeFullIndep]
  rw [decide_eq_decide]
  by_cases ha : A+1 ≤ a.val <;> by_cases hb : A+1 ≤ b.val
  · have s1 := modfact (2*B) (a.val - (A+1) + B) (by omega)
    have s2 := modfact (2*B) (b.val - (A+1) + B) (by omega)
    omega
  · omega
  · omega
  · omega

theorem resp_rot (A B : Nat) (hB : 0 < B) :
    RespectsIndep (globeRotIndep A B) (globeGen A B hB) := by
  intro u v h x
  simp only [globeRotIndep, decide_eq_true_eq] at h
  obtain ⟨_, hu, hv⟩ := h
  unfold globeGen
  rw [dif_pos hu, dif_pos hv]
  exact rot_comm A B hB _ _ x

theorem resp_full (A B : Nat) (hB : 0 < B) :
    RespectsIndep (globeFullIndep A B) (globeGen A B hB) := by
  intro u v h x
  simp only [globeFullIndep, decide_eq_true_eq] at h
  obtain ⟨_, ⟨hu, hv⟩ | ⟨hu, hv, huv⟩⟩ := h
  · unfold globeGen
    rw [dif_pos hu, dif_pos hv]
    exact rot_comm A B hB _ _ x
  · unfold globeGen
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact flip_comm A B hB _ _ huv.symm x

end OMA.W2663

theorem OMA.solution : type_of% @OMA.S_mo_462618.main := by
  refine ⟨?_, ?_, ?_, OMA.W2663.part4⟩
  · intro N I hI
    exact ⟨fun k => OMA.W2663.part1_enum I hI k, OMA.W2663.main_e I hI⟩
  · intro N I G gen hI hR
    exact OMA.W2663.part2 I G gen hI hR
  · intro A B hB
    obtain ⟨h1, h2, h3⟩ := OMA.W2663.part3a A B hB
    exact ⟨h1, h2, h3, OMA.W2663.indep_rot A B, OMA.W2663.indep_full A B,
      OMA.W2663.resp_rot A B hB, OMA.W2663.resp_full A B hB,
      OMA.W2663.cliquePoly_rot A B, OMA.W2663.cliquePoly_full A B⟩
