import OMAStatements.S_mo_370310
import Mathlib

namespace MO370310
open OMA.S_mo_370310

theorem cut_lemma {α : Type*} (s : α → Prop) :
    ∀ (p : List α) (a z : α), p.head? = some a → p.getLast? = some z → ¬ s a → s z →
      ∃ e ∈ p.zip p.tail, ¬ s e.1 ∧ s e.2 := by
  intro p
  induction p with
  | nil => intro a z h; simp at h
  | cons x t ih =>
    intro a z ha hz hsa hsz
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hz
      subst hz
      exact absurd hsz hsa
    | cons y t' =>
      by_cases hy : s y
      · exact ⟨(x, y), by simp, hsa, hy⟩
      · rw [List.getLast?_cons_cons] at hz
        obtain ⟨e, he, h1, h2⟩ := ih y z rfl hz hy hsz
        refine ⟨e, ?_, h1, h2⟩
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        right
        simpa using he

theorem sorted_consec {α : Type*} (κ : α → ℕ) :
    ∀ (l : List α), l.Pairwise (fun a b => κ a < κ b) → ∀ a b, (a, b) ∈ l.zip l.tail →
      κ a < κ b ∧ ∀ w ∈ l, κ w ≤ κ a ∨ κ b ≤ κ w := by
  intro l
  induction l with
  | nil => intro _ a b h; simp at h
  | cons x t ih =>
    intro hp a b hab
    cases t with
    | nil => simp at hab
    | cons y t' =>
      rw [List.pairwise_cons] at hp
      obtain ⟨hx, hp'⟩ := hp
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | hab
      · refine ⟨hx b (by simp), ?_⟩
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · left; exact le_refl _
        · right; exact le_refl _
        · right; exact le_of_lt ((List.pairwise_cons.1 hp').1 w hw)
      · obtain ⟨h1, h2⟩ := ih hp' a b (by simpa using hab)
        refine ⟨h1, ?_⟩
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · left; exact le_of_lt (hx a (List.of_mem_zip hab).1)
        · exact h2 w (by simpa using hw)

theorem isChain_iff_zip {α : Type*} (R : α → α → Prop) :
    ∀ l : List α, List.IsChain R l ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.isChain_cons_cons, isChain_iff_zip R (b :: l)]
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]

theorem hasEdge_pair {α : Type*} (a b x y : α) (h : HasEdge [a, b] x y) :
    (x = a ∧ y = b) ∨ (y = a ∧ x = b) := by
  have h2 := h.2
  simpa using h2

def occs {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) : List (Vertex v c) :=
  (List.finRange c).flatMap (fun j =>
    ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j))

theorem chain_eq {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    variableChain F i b
      = Vertex.variable i.castSucc :: (occs F i b ++ [Vertex.variable i.succ]) := rfl

theorem mem_occs {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (x : Vertex v c) :
    x ∈ occs F i b ↔ ∃ j k, F j k = (i, b) ∧ x = Vertex.occurrence j k := by
  simp only [occs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    beq_iff_eq]
  constructor
  · rintro ⟨j, k, hk, rfl⟩; exact ⟨j, k, hk, rfl⟩
  · rintro ⟨j, k, hk, rfl⟩; exact ⟨j, k, hk, rfl⟩

theorem mem_chain {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (x : Vertex v c) :
    x ∈ variableChain F i b ↔ x = Vertex.variable i.castSucc ∨ x = Vertex.variable i.succ ∨
      ∃ j k, F j k = (i, b) ∧ x = Vertex.occurrence j k := by
  rw [chain_eq]
  simp only [List.mem_cons, List.mem_append, mem_occs, List.not_mem_nil, or_false]
  exact or_congr Iff.rfl or_comm

def phi {v c : ℕ} (F : Formula v c) (i : Fin v) (θ : Bool → ℕ) : Vertex v c → ℕ
  | .start => 0
  | .finish => 3 * c + θ true + θ false + 7
  | .clause _ => 0
  | .variable i' => if i'.val ≤ i.val then 0 else 3 * c + θ true + θ false + 7
  | .occurrence j k =>
      if (F j k).1.val < i.val then 0
      else if i.val < (F j k).1.val then 3 * c + θ true + θ false + 7
      else 3 * j.val + k.val + 1 + θ (!(F j k).2)

theorem chain_sorted {v c : ℕ} (F : Formula v c) (i : Fin v) (θ : Bool → ℕ) (b : Bool) :
    (variableChain F i b).Pairwise (fun x y => phi F i θ x < phi F i θ y) := by
  rw [chain_eq, List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, ?_, List.pairwise_singleton _ _, ?_⟩
  · intro y hy
    simp only [List.mem_append, List.mem_singleton, mem_occs] at hy
    rcases hy with ⟨j, k, hk, rfl⟩ | rfl
    · simp [phi, hk]
    · simp [phi]
  · unfold occs
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_finRange 3).filter _)
      intro k1 k2 hk1 hk2 hlt
      simp only [List.mem_filter, beq_iff_eq] at hk1 hk2
      simp only [phi, hk1.2, hk2.2, lt_self_iff_false, if_false]
      have : k1.val < k2.val := hlt
      omega
    · refine List.Pairwise.imp ?_ (List.pairwise_lt_finRange c)
      intro j1 j2 hlt x hx y hy
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hx hy
      obtain ⟨k1, ⟨_, hk1⟩, rfl⟩ := hx
      obtain ⟨k2, ⟨_, hk2⟩, rfl⟩ := hy
      simp only [phi, hk1, hk2, lt_self_iff_false, if_false]
      have : j1.val < j2.val := hlt
      have := k1.isLt
      omega
  · intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    rw [mem_occs] at hx
    obtain ⟨j, k, hk, rfl⟩ := hx
    have := j.isLt
    have := k.isLt
    cases b <;> simp [phi, hk] <;> omega

theorem chain_low {v c : ℕ} (F : Formula v c) (i : Fin v) (θ : Bool → ℕ) (i' : Fin v) (b : Bool)
    (h : i'.val < i.val) : ∀ x ∈ variableChain F i' b, phi F i θ x = 0 := by
  intro x hx
  rw [mem_chain] at hx
  rcases hx with rfl | rfl | ⟨j, k, hk, rfl⟩
  · simp [phi]; omega
  · simp [phi]; omega
  · simp [phi, hk, h]

theorem chain_high {v c : ℕ} (F : Formula v c) (i : Fin v) (θ : Bool → ℕ) (i' : Fin v) (b : Bool)
    (h : i.val < i'.val) :
    ∀ x ∈ variableChain F i' b, phi F i θ x = 3 * c + θ true + θ false + 7 := by
  intro x hx
  rw [mem_chain] at hx
  rcases hx with rfl | rfl | ⟨j, k, hk, rfl⟩
  · simp [phi]; omega
  · simp [phi]; omega
  · simp [phi, hk, h]; omega

theorem var_cut {v c : ℕ} (F : Formula v c) (p : List (Vertex v c)) (hp : Valid F false p)
    (i : Fin v) (j1 : Fin c) (k1 : Fin 3) (j2 : Fin c) (k2 : Fin 3)
    (h1 : F j1 k1 = (i, true)) (h2 : F j2 k2 = (i, false)) :
    Vertex.occurrence j1 k1 ∈ p ∨ Vertex.occurrence j2 k2 ∈ p := by
  obtain ⟨θ, hθt, hθf⟩ : ∃ θ : Bool → ℕ, θ true = 3 * j1.val + k1.val ∧
      θ false = 3 * j2.val + k2.val :=
    ⟨fun b => if b then 3 * j1.val + k1.val else 3 * j2.val + k2.val, by simp, by simp⟩
  obtain ⟨hnd, hhead, hlast, hav⟩ := hp
  obtain ⟨e, he, hs1, hs2⟩ := cut_lemma (fun x => θ true + θ false + 1 < phi F i θ x) p _ _
    hhead hlast (by simp [phi]) (by simp only [phi]; omega)
  have hav' := hav e he
  obtain ⟨x, y⟩ := e
  have hmem : x ∈ p := (List.of_mem_zip he).1
  suffices h : x = Vertex.occurrence j1 k1 ∨ x = Vertex.occurrence j2 k2 by
    rcases h with h | h
    · left; rw [← h]; exact hmem
    · right; rw [← h]; exact hmem
  simp only at hs1 hs2 hav'
  simp only [available, Bool.false_eq_true, ↓reduceIte] at hav'
  have hk1 := k1.isLt
  have hk2 := k2.isLt
  rcases hav' with h | h | ⟨i', b', hne, h⟩
  · rcases hasEdge_pair _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [phi] at hs2
    · simp [phi] at hs2
  · rcases hasEdge_pair _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; apply hs1; simp only [phi, Fin.val_last]; have := i.isLt; rw [if_neg (by omega)]; omega
    · exfalso; apply hs1; simp only [phi]; omega
  · rcases lt_trichotomy i'.val i.val with hlt | heq | hgt
    · have hy : y ∈ variableChain F i' b' := by
        rcases h with h | h
        · exact List.mem_of_mem_tail (List.of_mem_zip h).2
        · exact (List.of_mem_zip h).1
      rw [chain_low F i θ i' b' hlt y hy] at hs2
      omega
    · have hii : i' = i := Fin.ext heq
      subst hii
      have hw : ∃ w ∈ variableChain F i' b', phi F i' θ w = θ true + θ false + 1 := by
        cases b'
        · refine ⟨Vertex.occurrence j2 k2, (mem_chain _ _ _ _).2 (Or.inr (Or.inr ⟨j2, k2, h2, rfl⟩)), ?_⟩
          simp [phi, h2]; omega
        · refine ⟨Vertex.occurrence j1 k1, (mem_chain _ _ _ _).2 (Or.inr (Or.inr ⟨j1, k1, h1, rfl⟩)), ?_⟩
          simp [phi, h1]; omega
      obtain ⟨w, hw, hwφ⟩ := hw
      rcases h with h | h
      · obtain ⟨hlt, hbetween⟩ := sorted_consec (phi F i' θ) _ (chain_sorted F i' θ b') x y h
        have hxφ : phi F i' θ x = θ true + θ false + 1 := by
          rcases hbetween w hw with h' | h' <;> omega
        have hx : x ∈ variableChain F i' b' := (List.of_mem_zip h).1
        rw [mem_chain] at hx
        rcases hx with rfl | rfl | ⟨j, k, hk, rfl⟩
        · simp [phi] at hxφ
        · simp [phi] at hxφ; omega
        · have hkk := k.isLt
          simp only [phi, hk, lt_self_iff_false, if_false] at hxφ
          cases b'
          · right
            simp only [Bool.not_false] at hxφ
            have hj : j = j2 := Fin.ext (by omega)
            have hk' : k = k2 := Fin.ext (by omega)
            rw [hj, hk']
          · left
            simp only [Bool.not_true] at hxφ
            have hj : j = j1 := Fin.ext (by omega)
            have hk' : k = k1 := Fin.ext (by omega)
            rw [hj, hk']
      · obtain ⟨hlt, _⟩ := sorted_consec (phi F i' θ) _ (chain_sorted F i' θ b') y x h
        omega
    · have hx : x ∈ variableChain F i' b' := by
        rcases h with h | h
        · exact (List.of_mem_zip h).1
        · exact List.mem_of_mem_tail (List.of_mem_zip h).2
      rw [chain_high F i θ i' b' hgt x hx] at hs1
      omega

def cside {v c : ℕ} (j : Fin c) : Vertex v c → Prop
  | .start => False
  | .finish => True
  | .variable _ => False
  | .clause j' => j.val < j'.val
  | .occurrence j' _ => j.val < j'.val

theorem clause_cut {v c : ℕ} (F : Formula v c) (q : List (Vertex v c)) (hq : Valid F true q)
    (j : Fin c) : ∃ k, Vertex.occurrence j k ∈ q := by
  obtain ⟨hnd, hhead, hlast, hav⟩ := hq
  obtain ⟨e, he, hs1, hs2⟩ := cut_lemma (cside j) q _ _ hhead hlast (by simp [cside])
    (by simp [cside])
  have hav' := hav e he
  obtain ⟨x, y⟩ := e
  have hmem : x ∈ q := (List.of_mem_zip he).1
  simp only at hs1 hs2 hav'
  simp only [available, ↓reduceIte] at hav'
  have hj := j.isLt
  rcases hav' with h | h | ⟨j', k, hne, h⟩
  · rcases hasEdge_pair _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [cside] at hs2
    · simp [cside] at hs2
  · rcases hasEdge_pair _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [cside] at hs1
    · simp [cside] at hs1
  · simp only [clauseChain, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [cside] at hs1 hs2; omega
    · simp [cside] at hs1 hs2
      have hjj : j' = j := Fin.ext (by omega)
      subst hjj
      exact ⟨k, hmem⟩
    · simp [cside] at hs1 hs2; omega
    · simp [cside] at hs1 hs2; omega

theorem no_both {v c : ℕ} (F : Formula v c) (p : List (Vertex v c)) (h1 : Valid F true p)
    (h0 : Valid F false p) : False := by
  obtain ⟨_, hh, hl, ha1⟩ := h1
  obtain ⟨_, _, _, ha0⟩ := h0
  cases p with
  | nil => simp at hh
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil => simp at hl
    | cons y t' =>
      have e1 := ha1 (Vertex.start, y) (by simp)
      have e0 := ha0 (Vertex.start, y) (by simp)
      simp only [available, ↓reduceIte] at e1
      simp only [available, Bool.false_eq_true, ↓reduceIte] at e0
      have hy1 : y = Vertex.clause 0 := by
        rcases e1 with h | h | ⟨j, k, hne, h⟩
        · rcases hasEdge_pair _ _ _ _ h with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · cases h
        · rcases hasEdge_pair _ _ _ _ h with ⟨h, _⟩ | ⟨_, h⟩
          · cases h
          · cases h
        · simp [clauseChain] at h
      have hy0 : y = Vertex.variable 0 := by
        rcases e0 with h | h | ⟨i, b, hne, h⟩
        · rcases hasEdge_pair _ _ _ _ h with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · cases h
        · rcases hasEdge_pair _ _ _ _ h with ⟨h, _⟩ | ⟨_, h⟩
          · cases h
          · cases h
        · have hs : Vertex.start ∈ variableChain F i b := by
            rcases h with h | h
            · exact (List.of_mem_zip h).1
            · exact List.mem_of_mem_tail (List.of_mem_zip h).2
          rw [mem_chain] at hs
          rcases hs with hs | hs | ⟨_, _, _, hs⟩ <;> cases hs
      rw [hy1] at hy0
      cases hy0

theorem backward {v c : ℕ} (F : Formula v c) (p q : List (Vertex v c)) (hd : DisjointInside p q)
    (hp : Valid F false p) (hq : Valid F true q) : Satisfiable F := by
  classical
  refine ⟨fun i => decide (∃ j k, F j k = (i, true) ∧ Vertex.occurrence j k ∉ p), ?_⟩
  intro j
  obtain ⟨k, hk⟩ := clause_cut F q hq j
  have hnp : Vertex.occurrence j k ∉ p := by
    intro h
    rcases hd _ h hk with h' | h' <;> cases h'
  refine ⟨k, ?_⟩
  rcases hF : F j k with ⟨i, b⟩
  cases b
  · simp only [decide_eq_false_iff_not]
    rintro ⟨j1, k1, hF1, hn1⟩
    rcases var_cut F p hp i j1 k1 j k hF1 hF with h | h
    · exact hn1 h
    · exact hnp h
  · simp only [decide_eq_true_eq]
    exact ⟨j, k, hF, hnp⟩

theorem build_chain {α : Type*} (R : α → α → Prop) :
    ∀ (n : ℕ) (A : Fin (n + 1) → α) (body : Fin n → List α) (f : α), R (A (Fin.last n)) f →
      (∀ i : Fin n, List.IsChain R (A i.castSucc :: (body i ++ [A i.succ]))) →
      List.IsChain R ((List.finRange n).flatMap (fun i => A i.castSucc :: body i)
        ++ [A (Fin.last n), f]) ∧
      ((List.finRange n).flatMap (fun i => A i.castSucc :: body i)
        ++ [A (Fin.last n), f]).head? = some (A 0) := by
  intro n
  induction n with
  | zero =>
    intro A body f hf _
    simp only [List.finRange_zero, List.flatMap_nil, List.nil_append]
    exact ⟨List.isChain_pair.2 hf, rfl⟩
  | succ n ih =>
    intro A body f hf hch
    obtain ⟨ih1, ih2⟩ := ih (fun i => A i.succ) (fun i => body i.succ) f hf (fun i => hch i.succ)
    have h0 := hch 0
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    constructor
    · rw [← List.cons_append, List.isChain_append] at h0
      rw [List.isChain_append]
      refine ⟨h0.1, ih1, ?_⟩
      intro x hx y hy
      have hy2 : y ∈ (some (A (Fin.succ 0)) : Option α) := by
        rw [← ih2]; exact hy
      exact h0.2.2 x hx y hy2
    · rfl

theorem getLast_aux {α : Type*} (s : α) (m : List α) (x f : α) :
    (s :: (m ++ [x, f])).getLast? = some f := by
  have h : s :: (m ++ [x, f]) = (s :: m ++ [x]) ++ [f] := by simp
  rw [h, List.getLast?_concat]

theorem chain_nodup {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (variableChain F i b).Nodup := by
  have h := chain_sorted F i (fun _ => 0) b
  exact List.Pairwise.imp (S := (· ≠ ·)) (fun {x y} h e => by rw [e] at h; exact lt_irrefl _ h) h

theorem block_nodup {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (Vertex.variable i.castSucc :: occs F i b).Nodup := by
  have h := chain_nodup F i b
  rw [chain_eq, List.nodup_cons, List.nodup_append] at h
  rw [List.nodup_cons]
  exact ⟨fun hm => h.1 (List.mem_append_left _ hm), h.2.1⟩

def vpath {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) : List (Vertex v c) :=
  Vertex.start :: ((List.finRange v).flatMap
    (fun i => Vertex.variable i.castSucc :: occs F i (!a i))
    ++ [Vertex.variable (Fin.last v), Vertex.finish])

def cpath {v c : ℕ} (κ : Fin c → Fin 3) : List (Vertex v c) :=
  Vertex.start :: ((List.finRange c).flatMap
    (fun j => [Vertex.clause j.castSucc, Vertex.occurrence j (κ j)])
    ++ [Vertex.clause (Fin.last c), Vertex.finish])

theorem mem_vmid {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (x : Vertex v c) :
    x ∈ (List.finRange v).flatMap (fun i => Vertex.variable i.castSucc :: occs F i (!a i)) ↔
      ∃ i : Fin v, x = Vertex.variable i.castSucc ∨
        ∃ j k, F j k = (i, !a i) ∧ x = Vertex.occurrence j k := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, mem_occs]

theorem mem_cmid {v c : ℕ} (κ : Fin c → Fin 3) (x : Vertex v c) :
    x ∈ (List.finRange c).flatMap
        (fun j => [Vertex.clause j.castSucc, Vertex.occurrence j (κ j)]) ↔
      ∃ j : Fin c, x = Vertex.clause j.castSucc ∨ x = Vertex.occurrence j (κ j) := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false]

theorem vpath_nodup {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) : (vpath F a).Nodup := by
  unfold vpath
  rw [List.nodup_cons, List.nodup_append, List.nodup_flatMap]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [List.mem_append, mem_vmid]
    rintro (⟨i, h | ⟨j, k, _, h⟩⟩ | h)
    · cases h
    · cases h
    · simp at h
  · intro i _
    exact block_nodup F i _
  · refine List.Pairwise.imp ?_ (List.nodup_finRange v)
    intro i i' hne
    show List.Disjoint _ _
    intro x hx hx'
    simp only [List.mem_cons, mem_occs] at hx hx'
    rcases hx with rfl | ⟨j, k, hk, rfl⟩
    · rcases hx' with h | ⟨j', k', hk', h⟩
      · exact hne (Fin.castSucc_injective _ (Vertex.variable.inj h))
      · cases h
    · rcases hx' with h | ⟨j', k', hk', h⟩
      · cases h
      · have hj := (Vertex.occurrence.inj h).1
        have hk2 := (Vertex.occurrence.inj h).2
        rw [← hj, ← hk2, hk] at hk'
        exact hne (Prod.mk.inj hk').1
  · simp
  · intro x hx y hy
    rw [mem_vmid] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨i, rfl | ⟨j, k, hk, rfl⟩⟩ := hx
    · rcases hy with rfl | rfl
      · intro h; exact Fin.castSucc_ne_last i (Vertex.variable.inj h)
      · simp
    · rcases hy with rfl | rfl <;> simp

theorem vpath_valid {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) :
    Valid F false (vpath F a) := by
  have hlastedge : available F false (Vertex.variable (Fin.last v)) Vertex.finish := by
    simp only [available, Bool.false_eq_true, ↓reduceIte]
    right; left
    exact ⟨by simp, Or.inl (by simp)⟩
  have hblocks : ∀ i : Fin v, List.IsChain (available F false)
      (Vertex.variable i.castSucc :: (occs F i (!a i) ++ [Vertex.variable i.succ])) := by
    intro i
    rw [isChain_iff_zip, ← chain_eq]
    intro e he
    simp only [available, Bool.false_eq_true, ↓reduceIte]
    right; right
    refine ⟨i, !a i, ?_, Or.inl he⟩
    have := (sorted_consec (phi F i (fun _ => 0)) _ (chain_sorted F i (fun _ => 0) (!a i))
      e.1 e.2 he).1
    intro heq
    rw [heq] at this
    exact lt_irrefl _ this
  obtain ⟨h1, h2⟩ := build_chain (available F false) v Vertex.variable
    (fun i => occs F i (!a i)) Vertex.finish hlastedge hblocks
  refine ⟨vpath_nodup F a, rfl, ?_, ?_⟩
  · exact getLast_aux _ _ _ _
  · refine (isChain_iff_zip (available F false) (vpath F a)).1 ?_
    unfold vpath
    rw [List.isChain_cons]
    refine ⟨?_, h1⟩
    intro y hy
    have hy2 : y ∈ (some (Vertex.variable 0) : Option (Vertex v c)) := by
      rw [← h2]; exact hy
    simp only [Option.mem_def, Option.some.injEq] at hy2
    subst hy2
    simp only [available, Bool.false_eq_true, ↓reduceIte]
    left
    exact ⟨by simp, Or.inl (by simp)⟩

theorem cpath_nodup {v c : ℕ} (κ : Fin c → Fin 3) : (cpath κ : List (Vertex v c)).Nodup := by
  unfold cpath
  rw [List.nodup_cons, List.nodup_append, List.nodup_flatMap]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [List.mem_append, mem_cmid]
    rintro (⟨j, h | h⟩ | h)
    · cases h
    · cases h
    · simp at h
  · intro j _
    simp
  · refine List.Pairwise.imp ?_ (List.nodup_finRange c)
    intro j j' hne
    show List.Disjoint _ _
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl
    · rcases hx' with h | h
      · exact hne (Fin.castSucc_injective _ (Vertex.clause.inj h))
      · cases h
    · rcases hx' with h | h
      · cases h
      · exact hne (Vertex.occurrence.inj h).1
  · simp
  · intro x hx y hy
    rw [mem_cmid] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨j, rfl | rfl⟩ := hx
    · rcases hy with rfl | rfl
      · intro h; exact Fin.castSucc_ne_last j (Vertex.clause.inj h)
      · simp
    · rcases hy with rfl | rfl <;> simp

theorem cpath_valid {v c : ℕ} (F : Formula v c) (κ : Fin c → Fin 3) :
    Valid F true (cpath κ) := by
  have hlastedge : available F true (Vertex.clause (Fin.last c)) Vertex.finish := by
    simp only [available, ↓reduceIte]
    right; left
    exact ⟨by simp, Or.inl (by simp)⟩
  have hblocks : ∀ j : Fin c, List.IsChain (available F true)
      (Vertex.clause j.castSucc :: ([Vertex.occurrence j (κ j)] ++ [Vertex.clause j.succ])) := by
    intro j
    rw [isChain_iff_zip]
    intro e he
    simp only [available, ↓reduceIte]
    right; right
    refine ⟨j, κ j, ?_, Or.inl he⟩
    simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := build_chain (available F true) c Vertex.clause
    (fun j => [Vertex.occurrence j (κ j)]) Vertex.finish hlastedge hblocks
  refine ⟨cpath_nodup κ, rfl, ?_, ?_⟩
  · exact getLast_aux _ _ _ _
  · refine (isChain_iff_zip (available F true) (cpath κ)).1 ?_
    unfold cpath
    rw [List.isChain_cons]
    refine ⟨?_, h1⟩
    intro y hy
    have hy2 : y ∈ (some (Vertex.clause 0) : Option (Vertex v c)) := by
      rw [← h2]; exact hy
    simp only [Option.mem_def, Option.some.injEq] at hy2
    subst hy2
    simp only [available, ↓reduceIte]
    left
    exact ⟨by simp, Or.inl (by simp)⟩

theorem paths_disjoint {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (κ : Fin c → Fin 3)
    (hκ : ∀ j, a (F j (κ j)).1 = (F j (κ j)).2) : DisjointInside (vpath F a) (cpath κ) := by
  intro x hx hx'
  unfold vpath at hx
  unfold cpath at hx'
  rw [List.mem_cons, List.mem_append, mem_vmid] at hx
  rw [List.mem_cons, List.mem_append, mem_cmid] at hx'
  rcases hx with rfl | ⟨i, rfl | ⟨j, k, hk, rfl⟩⟩ | hx
  · left; rfl
  · exfalso
    rcases hx' with h | ⟨j, h | h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp at h
  · exfalso
    rcases hx' with h | ⟨j', h | h⟩ | h
    · cases h
    · cases h
    · have hj : j = j' := (Vertex.occurrence.inj h).1
      have hk2 : k = κ j' := (Vertex.occurrence.inj h).2
      have h3 := hκ j'
      rw [← hj] at h3 hk2
      rw [← hk2, hk] at h3
      simp at h3
    · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exfalso
      rcases hx' with h | ⟨j, h | h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp at h
    · right; rfl

end MO370310

theorem OMA.solution : type_of% @OMA.S_mo_370310.main := by
  intro v c F
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    exact MO370310.no_both F p (hp true) (hp false)
  · rintro ⟨a, ha⟩
    choose κ hκ using ha
    refine ⟨MO370310.vpath F a, MO370310.cpath κ, MO370310.paths_disjoint F a κ hκ, ?_⟩
    intro period
    cases period
    · exact Or.inl (MO370310.vpath_valid F a)
    · exact Or.inr (MO370310.cpath_valid F κ)
  · rintro ⟨p, q, hd, hv⟩
    rcases hv true with h1 | h1 <;> rcases hv false with h0 | h0
    · exact (MO370310.no_both F p h1 h0).elim
    · exact MO370310.backward F q p (fun x hx hx' => hd x hx' hx) h0 h1
    · exact MO370310.backward F p q hd h0 h1
    · exact (MO370310.no_both F q h1 h0).elim
