import OMAStatements.S_opg_stable_set_meeting_all_longest_directed_paths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Disproof of the Laborde-Payan-Xuong Conjecture

We formally refute the Laborde-Payan-Xuong conjecture (1982/1983) via the 868-vertex
oriented graph counterexample D_28 constructed by Jiangdong Ai, Xiangjun Wang, and
Ruibo Zhao in Counterexamples to the Laborde-Payan-Xuong Conjecture and the Directed
Path Partition Conjecture (arXiv:2611.36316, November 2026).

Overview:
1. A 14-vertex oriented gadget G with entry set X and triangle T satisfies that every
   directed path in G starting in X has at most 12 vertices, and any 12-vertex path
   starting in X ends in T. Moreover, for each t_j in T, G - t_j has a 12-vertex path
   from X to T.
2. For each k in [15, 28], block F_k attaches a prefix path L of length k - 12 feeding
   into X, a suffix path R of length 28 - k fed from T, and a hub vertex z adjacent to
   every vertex of H_k = F_k - z except T.
3. The 868-vertex oriented graph D_28 links 28 blocks F^0, ..., F^27 along a directed
   spine z_0 -> z_1 -> ... -> z_27, using converse blocks for i < 14 and forward blocks
   for i >= 14. Every directed path in D_28 has at most 28 vertices, and no stable set
   meets every 28-vertex directed path.
-/

namespace OMA.P_opg_stable_set_meeting_all_longest_directed_paths

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

/-! ## Section 1: The 14-vertex gadget G -/

/-- Vertices of the 14-vertex oriented gadget G. -/
inductive GV : Type
  | t : Fin 3 → GV
  | u : Fin 3 → GV
  | x : Fin 3 → GV
  | w : Fin 3 → GV
  | p : GV
  | q : GV
  deriving DecidableEq

/-- Cyclic successor on Fin 3. -/
def next3 (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor on Fin 3. -/
def prev3 (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- Encoding GV into Fin 14 to certify cardinality 14 and finiteness. -/
def GV.toFin : GV → Fin 14
  | .t i => ⟨i.val, by omega⟩
  | .u i => ⟨3 + i.val, by omega⟩
  | .x i => ⟨6 + i.val, by omega⟩
  | .w i => ⟨9 + i.val, by omega⟩
  | .p => ⟨12, by omega⟩
  | .q => ⟨13, by omega⟩

theorem GV.toFin_injective : Function.Injective GV.toFin := by
  intro a b h
  cases a <;> cases b <;> simp [GV.toFin, Fin.ext_iff] at h <;> try omega
  · exact congrArg GV.t (Fin.ext h)
  · exact congrArg GV.u (Fin.ext (by omega))
  · exact congrArg GV.x (Fin.ext (by omega))
  · exact congrArg GV.w (Fin.ext (by omega))
  · rfl
  · rfl

instance : Finite GV := Finite.of_injective GV.toFin GV.toFin_injective

/-- Out-neighborhood list of each vertex in the gadget G. -/
def gOut : GV → List GV
  | .t i => [.t (next3 i), .u i]
  | .u i => [.t (next3 i), .x (next3 i)]
  | .x i => [.u i, .w i]
  | .w i => [.x (next3 i), .p]
  | .p => [.q]
  | .q => [.w 0, .w 1, .w 2]

/-- Adjacency in the gadget G. -/
def GAdj (a b : GV) : Prop := b ∈ gOut a

instance (a b : GV) : Decidable (GAdj a b) :=
  inferInstanceAs (Decidable (b ∈ gOut a))

theorem GAdj_irrefl (v : GV) : ¬ GAdj v v := by
  cases v with
  | t i => fin_cases i <;> decide
  | u i => fin_cases i <;> decide
  | x i => fin_cases i <;> decide
  | w i => fin_cases i <;> decide
  | p => decide
  | q => decide

/-- Membership predicate for the triangle T. -/
def isT : GV → Bool
  | .t _ => true
  | _ => false

/-- Membership predicate for the entry set X. -/
def isX : GV → Bool
  | .x _ => true
  | _ => false

/-- Exhaustive DFS checker verifying that every simple path in G extending the
    already-visited list from cur has at most 12 vertices, and ends in T if it has 12. -/
def okPaths : ℕ → List GV → GV → Bool
  | 0, _, _ => false
  | fuel + 1, visited, cur =>
    let len := visited.length + 1
    (decide (len < 12) || (decide (len = 12) && isT cur)) &&
    (gOut cur).all fun nxt =>
      if nxt ∈ visited then true else okPaths fuel (cur :: visited) nxt

theorem okPaths_start_x : ∀ i : Fin 3, okPaths 14 [] (.x i) = true := by
  decide

/-- List-level directed path predicate in G. -/
def IsGPath : List GV → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => GAdj a b ∧ IsGPath (b :: rest)

theorem okPaths_sound :
    ∀ (rest : List GV) (fuel : ℕ) (visited : List GV) (cur : GV),
      okPaths fuel visited cur = true →
      IsGPath (cur :: rest) →
      (cur :: rest).Nodup →
      (∀ v ∈ visited, v ∉ cur :: rest) →
      visited.length + (cur :: rest).length ≤ 12 ∧
      (visited.length + (cur :: rest).length = 12 →
        isT ((cur :: rest).getLast (List.cons_ne_nil _ _)) = true) := by
  intro rest
  induction rest with
  | nil =>
    intro fuel visited cur hok _ _ _
    cases fuel with
    | zero => simp [okPaths] at hok
    | succ f =>
      simp only [okPaths, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      simp only [List.length_singleton, List.getLast_singleton]
      rcases hok.1 with hlt | ⟨heq, ht⟩
      · exact ⟨by omega, fun h => by omega⟩
      · exact ⟨by omega, fun _ => ht⟩
  | cons nxt tail ih =>
    intro fuel visited cur hok hpath hnodup hdisj
    cases fuel with
    | zero => simp [okPaths] at hok
    | succ f =>
      simp only [okPaths, Bool.and_eq_true, List.all_eq_true] at hok
      have hadj : GAdj cur nxt := hpath.1
      have hpath' : IsGPath (nxt :: tail) := hpath.2
      have hnodup_tail : (nxt :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have hcur_not_tail : cur ∉ nxt :: tail := (List.nodup_cons.mp hnodup).1
      have hnxt_not_vis : nxt ∉ visited := by
        intro hmem
        exact hdisj nxt hmem (List.mem_cons_of_mem cur (List.mem_cons_self ..))
      have hok_nxt : okPaths f (cur :: visited) nxt = true := by
        have hall := hok.2 nxt hadj
        simpa [hnxt_not_vis] using hall
      have hdisj' : ∀ v ∈ cur :: visited, v ∉ nxt :: tail := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hvis
        · exact hcur_not_tail
        · intro hmem
          exact hdisj v hvis (List.mem_cons_of_mem cur hmem)
      have hres := ih f (cur :: visited) nxt hok_nxt hpath' hnodup_tail hdisj'
      have hlen : (cur :: visited).length + (nxt :: tail).length =
          visited.length + (cur :: nxt :: tail).length := by
        simp only [List.length_cons]
        omega
      have hlast : (cur :: nxt :: tail).getLast (List.cons_ne_nil _ _) =
          (nxt :: tail).getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      rw [← hlen, hlast]
      exact hres

theorem isGPath_ofFn :
    ∀ {m : ℕ} (f : Fin (m + 1) → GV),
      (∀ i : Fin m, GAdj (f i.castSucc) (f i.succ)) →
      IsGPath (List.ofFn f) := by
  intro m
  induction m with
  | zero =>
    intro f _
    simp [List.ofFn_succ, IsGPath]
  | succ m ih =>
    intro f hadj
    rw [List.ofFn_succ]
    have htail := ih (fun i => f i.succ) (fun i => hadj i.succ)
    have hcons : List.ofFn (fun i : Fin (m + 1) => f i.succ) =
        f (Fin.succ 0) :: List.ofFn (fun i : Fin m => f i.succ.succ) := by
      rw [List.ofFn_succ]
    rw [hcons] at htail ⊢
    exact ⟨hadj 0, htail⟩

theorem getLast_ofFn {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    (List.ofFn f).getLast (by simp) = f ⟨m, Nat.lt_succ_self m⟩ := by
  rw [List.getLast_eq_getElem]
  simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]

/-- Core gadget lemma (Lemma 2.1): any directed path in G starting in X has at most
    12 vertices, and ends in T if it has 12 vertices. -/
theorem lem_gadget {m : ℕ} (f : Fin (m + 1) → GV)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, GAdj (f i.castSucc) (f i.succ))
    (hstart : isX (f 0) = true) :
    m + 1 ≤ 12 ∧ (m + 1 = 12 → isT (f ⟨m, Nat.lt_succ_self m⟩) = true) := by
  have hx : ∃ i : Fin 3, f 0 = .x i := by
    cases h0 : f 0 with
    | x i => exact ⟨i, rfl⟩
    | t _ => rw [h0] at hstart; simp [isX] at hstart
    | u _ => rw [h0] at hstart; simp [isX] at hstart
    | w _ => rw [h0] at hstart; simp [isX] at hstart
    | p => rw [h0] at hstart; simp [isX] at hstart
    | q => rw [h0] at hstart; simp [isX] at hstart
  rcases hx with ⟨ix, hix⟩
  have hof : List.ofFn f = f 0 :: List.ofFn (fun i : Fin m => f i.succ) := List.ofFn_succ
  have hnodup : (f 0 :: List.ofFn (fun i : Fin m => f i.succ)).Nodup := by
    rw [← hof]
    exact List.nodup_ofFn.mpr hinj
  have hpath : IsGPath (f 0 :: List.ofFn (fun i : Fin m => f i.succ)) := by
    rw [← hof]
    exact isGPath_ofFn f hadj
  have hok : okPaths 14 [] (f 0) = true := by
    rw [hix]
    exact okPaths_start_x ix
  have hres := okPaths_sound (List.ofFn (fun i : Fin m => f i.succ)) 14 [] (f 0)
    hok hpath hnodup (by simp)
  have hlen : ([] : List GV).length + (f 0 :: List.ofFn (fun i : Fin m => f i.succ)).length =
      m + 1 := by
    rw [← hof]
    simp
  rw [hlen] at hres
  refine ⟨hres.1, fun hm => ?_⟩
  have hlast := hres.2 hm
  have hgl : (f 0 :: List.ofFn (fun i : Fin m => f i.succ)).getLast (List.cons_ne_nil _ _) =
      f ⟨m, Nat.lt_succ_self m⟩ := by
    have h1 := getLast_ofFn f
    simpa only [hof] using h1
  rwa [hgl] at hlast

/-- Witness path Q_j of order 12 in G avoiding t_j (Lemma 2.2). -/
def witnessG (j : Fin 3) : Fin 12 → GV :=
  ![.x (prev3 j), .w (prev3 j), .p, .q, .w j, .x (next3 j),
    .u (next3 j), .t (prev3 j), .u (prev3 j), .x j, .u j, .t (next3 j)]

theorem witnessG_inj : ∀ j : Fin 3, Function.Injective (witnessG j) := by
  decide

theorem witnessG_adj :
    ∀ j : Fin 3, ∀ i : Fin 11, GAdj (witnessG j i.castSucc) (witnessG j i.succ) := by
  decide

theorem witnessG_start : ∀ j : Fin 3, isX (witnessG j 0) = true := by
  decide

theorem witnessG_end : ∀ j : Fin 3, isT (witnessG j ⟨11, by decide⟩) = true := by
  decide

theorem witnessG_avoid : ∀ j : Fin 3, ∀ i : Fin 12, witnessG j i ≠ .t j := by
  decide

theorem triangle_adj :
    ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → GAdj (.t j₁) (.t j₂) ∨ GAdj (.t j₂) (.t j₁) := by
  decide

/-! ## Section 2: Blocks F_k and H_k (15 <= k <= 28) -/

/-- Vertices of H_k = F_k - z for 15 <= k <= 28. -/
inductive HV (k : ℕ) : Type
  | l : Fin (k - 12) → HV k
  | g : GV → HV k
  | r : Fin (28 - k) → HV k
  deriving DecidableEq

/-- Equivalence embedding HV k into Fin (k - 12) ⊕ GV ⊕ Fin (28 - k) for Finite. -/
def HV.toSum {k : ℕ} : HV k → Fin (k - 12) ⊕ GV ⊕ Fin (28 - k)
  | .l a => Sum.inl a
  | .g v => Sum.inr (Sum.inl v)
  | .r b => Sum.inr (Sum.inr b)

theorem HV.toSum_injective {k : ℕ} : Function.Injective (@HV.toSum k) := by
  intro a b h
  cases a <;> cases b <;> simp [HV.toSum] at h <;> simp [h]

instance (k : ℕ) : Finite (HV k) :=
  Finite.of_injective HV.toSum HV.toSum_injective

/-- Arcs of H_k. -/
def HAdj (k : ℕ) : HV k → HV k → Prop
  | .l a, .l a' => a.val + 1 = a'.val
  | .l a, .g v => a.val + 1 = k - 12 ∧ isX v = true
  | .g v, .g v' => GAdj v v'
  | .g v, .r b => isT v = true ∧ b.val = 0
  | .r b, .r b' => b.val + 1 = b'.val
  | _, _ => False

theorem HAdj_irrefl (k : ℕ) (v : HV k) : ¬ HAdj k v v := by
  cases v with
  | l a => simp [HAdj]
  | g v => exact GAdj_irrefl v
  | r b => simp [HAdj]

/-- In-neighbors of z in F_k. -/
def inNbrZ (k : ℕ) : HV k → Prop
  | .l _ => True
  | .g v => isT v = false
  | .r _ => False

/-- Out-neighbors of z in F_k. -/
def outNbrZ (k : ℕ) : HV k → Prop
  | .r _ => True
  | _ => False

/-- Arcs of F_k on Option (HV k), where none represents z and some v represents v in H_k. -/
def FAdj (k : ℕ) : Option (HV k) → Option (HV k) → Prop
  | some u, some v => HAdj k u v
  | some u, none => inNbrZ k u
  | none, some v => outNbrZ k v
  | none, none => False

theorem FAdj_irrefl (k : ℕ) (v : Option (HV k)) : ¬ FAdj k v v := by
  cases v with
  | none => simp [FAdj]
  | some u => exact HAdj_irrefl k u

theorem FAdj_z_covers (k : ℕ) (v : HV k) :
    (∃ j : Fin 3, v = .g (.t j)) ∨ FAdj k (some v) none ∨ FAdj k none (some v) := by
  cases v with
  | l _ => exact Or.inr (Or.inl trivial)
  | r _ => exact Or.inr (Or.inr trivial)
  | g gv =>
    cases gv with
    | t j => exact Or.inl ⟨j, rfl⟩
    | u _ => exact Or.inr (Or.inl rfl)
    | x _ => exact Or.inr (Or.inl rfl)
    | w _ => exact Or.inr (Or.inl rfl)
    | p => exact Or.inr (Or.inl rfl)
    | q => exact Or.inr (Or.inl rfl)

/-- Zone index (0 = L, 1 = G, 2 = R) of a vertex in H_k. -/
def hZone {k : ℕ} : HV k → ℕ
  | .l _ => 0
  | .g _ => 1
  | .r _ => 2

theorem hZone_mono_step {k : ℕ} {u v : HV k} (h : HAdj k u v) : hZone u ≤ hZone v := by
  cases u <;> cases v <;> simp [HAdj, hZone] at h ⊢

theorem hZone_no_L_to_R {k : ℕ} {u v : HV k} (h : HAdj k u v)
    (hu : hZone u = 0) (hv : hZone v = 2) : False := by
  cases u <;> cases v <;> simp [HAdj, hZone] at h hu hv

theorem hZone_mono {k m : ℕ} {p : Fin (m + 1) → HV k}
    (hadj : ∀ i : Fin m, HAdj k (p i.castSucc) (p i.succ)) :
    ∀ {a b : Fin (m + 1)}, a ≤ b → hZone (p a) ≤ hZone (p b) := by
  intro a b hab
  have haux : ∀ d : ℕ, ∀ (a : Fin (m + 1)) (h : a.val + d < m + 1),
      hZone (p a) ≤ hZone (p ⟨a.val + d, h⟩) := by
    intro d
    induction d with
    | zero =>
      intro a h
      exact le_rfl
    | succ d ih =>
      intro a h
      have h1 : a.val + d < m + 1 := by omega
      have hstep := hZone_mono_step (hadj ⟨a.val + d, by omega⟩)
      have hprev := ih a h1
      exact le_trans hprev hstep
  have hspec := haux (b.val - a.val) a (by omega)
  have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by
    ext
    dsimp
    omega
  rwa [hb] at hspec

/-- Cardinality bound for an injective map from a sub-interval into Fin N. -/
theorem interval_card_le_fin {k m N : ℕ} {p : Fin (m + 1) → HV k}
    (hinj : Function.Injective p)
    (lo hi : ℕ) (hhi : hi ≤ m + 1)
    (proj : ∀ i : Fin (m + 1), lo ≤ i.val → i.val < hi → Fin N)
    (hproj_inj : ∀ (i j : Fin (m + 1)) (hi1 : lo ≤ i.val) (hi2 : i.val < hi)
      (hj1 : lo ≤ j.val) (hj2 : j.val < hi),
      proj i hi1 hi2 = proj j hj1 hj2 → p i = p j) :
    hi - lo ≤ N := by
  let f : Fin (hi - lo) → Fin N := fun t =>
    proj ⟨lo + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hf : Function.Injective f := by
    intro s t hst
    have hp := hproj_inj ⟨lo + s.val, by omega⟩ ⟨lo + t.val, by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hst
    have heq := hinj hp
    have hv : lo + s.val = lo + t.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simpa using hcard

/-- Decompose a directed path in H_k into contiguous L, G, R intervals. -/
theorem block_zone_bounds {k m : ℕ} (p : Fin (m + 1) → HV k)
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, HAdj k (p i.castSucc) (p i.succ)) :
    ∃ a b : ℕ,
      a ≤ b ∧ b ≤ m + 1 ∧
      (∀ i : Fin (m + 1), i.val < a → ∃ x, p i = .l x) ∧
      (∀ i : Fin (m + 1), a ≤ i.val → i.val < b → ∃ v, p i = .g v) ∧
      (∀ i : Fin (m + 1), b ≤ i.val → ∃ y, p i = .r y) ∧
      a ≤ k - 12 ∧
      b - a ≤ 14 ∧
      (m + 1) - b ≤ 28 - k ∧
      (0 < a → a < b →
        b - a ≤ 12 ∧
        (b - a = 12 → ∀ (hb1 : b - 1 < m + 1) (v : GV), p ⟨b - 1, hb1⟩ = .g v → isT v = true)) ∧
      (a = b → a = 0 ∨ b = m + 1) := by
  classical
  let sL : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => hZone (p i) = 0)
  let sLG : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => hZone (p i) ≤ 1)
  let a := sL.card
  let b := sLG.card
  have hmono : ∀ {x y : Fin (m + 1)}, x ≤ y → hZone (p x) ≤ hZone (p y) :=
    fun hxy => hZone_mono hadj hxy
  have hsL_sub : sL ⊆ sLG := by
    intro i hi
    simp only [sL, sLG, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hab : a ≤ b := Finset.card_le_card hsL_sub
  have hbm : b ≤ m + 1 := by
    simpa using Finset.card_le_univ sLG
  -- Every downward-closed subset of Fin (m + 1) is an initial segment {i | i.val < card}
  have hdown_eq : ∀ (S : Finset (Fin (m + 1))),
      (∀ i j : Fin (m + 1), i ≤ j → j ∈ S → i ∈ S) →
      ∀ i : Fin (m + 1), i ∈ S ↔ i.val < S.card := by
    intro S hdown i
    constructor
    · intro hi
      have hsub : (Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ i.val)) ⊆ S := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hdown j i hj hi
      have hcard_le := Finset.card_le_card hsub
      have hfilt_card :
          (Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ i.val)).card = i.val + 1 := by
        let e : Fin (i.val + 1) ↪ Fin (m + 1) :=
          ⟨fun t => ⟨t.val, by omega⟩, fun x y h => Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h)⟩
        have hmap : Finset.univ.map e =
            Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ i.val) := by
          ext j
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
          constructor
          · rintro ⟨t, rfl⟩
            exact Nat.lt_succ_iff.mp t.isLt
          · intro hj
            exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
        rw [← hmap, Finset.card_map, Finset.card_fin]
      omega
    · intro hlt
      by_contra hni
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hni (hdown i j (Nat.le_of_not_lt hge) hj)
      have hcard_le := Finset.card_le_card hsub
      have hfilt_card :
          (Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val)).card = i.val := by
        let e : Fin i.val ↪ Fin (m + 1) :=
          ⟨fun t => ⟨t.val, by omega⟩, fun x y h => Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h)⟩
        have hmap : Finset.univ.map e =
            Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val) := by
          ext j
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
          constructor
          · rintro ⟨t, rfl⟩
            exact t.isLt
          · intro hj
            exact ⟨⟨j.val, hj⟩, rfl⟩
        rw [← hmap, Finset.card_map, Finset.card_fin]
      omega
  have hsL_iff : ∀ i : Fin (m + 1), hZone (p i) = 0 ↔ i.val < a := by
    intro i
    have h := hdown_eq sL (by
      intro x y hxy hy
      simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have := hmono hxy
      omega) i
    simpa [sL, a] using h
  have hsLG_iff : ∀ i : Fin (m + 1), hZone (p i) ≤ 1 ↔ i.val < b := by
    intro i
    have h := hdown_eq sLG (by
      intro x y hxy hy
      simp only [sLG, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have := hmono hxy
      omega) i
    simpa [sLG, b] using h
  have hL : ∀ i : Fin (m + 1), i.val < a → ∃ x, p i = .l x := by
    intro i hi
    have hz := (hsL_iff i).mpr hi
    cases hpi : p i with
    | l x => exact ⟨x, rfl⟩
    | g _ => simp [hpi, hZone] at hz
    | r _ => simp [hpi, hZone] at hz
  have hG : ∀ i : Fin (m + 1), a ≤ i.val → i.val < b → ∃ v, p i = .g v := by
    intro i hi1 hi2
    have hz1 : hZone (p i) ≠ 0 := by
      intro h0
      have := (hsL_iff i).mp h0
      omega
    have hz2 : hZone (p i) ≤ 1 := (hsLG_iff i).mpr hi2
    cases hpi : p i with
    | l _ => simp [hpi, hZone] at hz1
    | g v => exact ⟨v, rfl⟩
    | r _ => simp [hpi, hZone] at hz2
  have hR : ∀ i : Fin (m + 1), b ≤ i.val → ∃ y, p i = .r y := by
    intro i hi
    have hz : ¬ hZone (p i) ≤ 1 := by
      intro hle
      have := (hsLG_iff i).mp hle
      omega
    cases hpi : p i with
    | l _ => simp [hpi, hZone] at hz
    | g _ => simp [hpi, hZone] at hz
    | r y => exact ⟨y, rfl⟩
  have ha_le : a ≤ k - 12 := by
    have h0 : a - 0 ≤ k - 12 := interval_card_le_fin hinj 0 a (by omega)
      (fun i _ hi2 => (hL i hi2).choose)
      (fun i j _ hi2 _ hj2 heq => by
        rw [(hL i hi2).choose_spec, (hL j hj2).choose_spec, heq])
    omega
  have hba_le : b - a ≤ 14 := by
    exact interval_card_le_fin hinj a b hbm
      (fun i hi1 hi2 => (hG i hi1 hi2).choose.toFin)
      (fun i j hi1 hi2 hj1 hj2 heq => by
        have hgv := GV.toFin_injective heq
        rw [(hG i hi1 hi2).choose_spec, (hG j hj1 hj2).choose_spec, hgv])
  have hmb_le : (m + 1) - b ≤ 28 - k := by
    exact interval_card_le_fin hinj b (m + 1) le_rfl
      (fun i hi1 _ => (hR i hi1).choose)
      (fun i j hi1 _ hj1 _ heq => by
        rw [(hR i hi1).choose_spec, (hR j hj1).choose_spec, heq])
  have hG_strict : 0 < a → a < b →
      b - a ≤ 12 ∧
      (b - a = 12 → ∀ (hb1 : b - 1 < m + 1) (v : GV), p ⟨b - 1, hb1⟩ = .g v → isT v = true) := by
    intro ha_pos hab_lt
    let gLen := b - a - 1
    have hgLen : gLen + 1 = b - a := by omega
    let gPath : Fin (gLen + 1) → GV := fun t =>
      (hG ⟨a + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)).choose
    have hgPath_spec : ∀ t : Fin (gLen + 1), p ⟨a + t.val, by omega⟩ = .g (gPath t) :=
      fun t => (hG ⟨a + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)).choose_spec
    have hg_inj : Function.Injective gPath := by
      intro s t hst
      have hp : p ⟨a + s.val, by omega⟩ = p ⟨a + t.val, by omega⟩ := by
        rw [hgPath_spec s, hgPath_spec t, hst]
      have hv := congrArg Fin.val (hinj hp)
      dsimp at hv
      exact Fin.ext (by omega)
    have hg_adj : ∀ t : Fin gLen, GAdj (gPath t.castSucc) (gPath t.succ) := by
      intro t
      have ha_step := hadj ⟨a + t.val, by omega⟩
      have h1 : (⟨a + t.val, by omega⟩ : Fin m).castSucc = ⟨a + t.castSucc.val, by omega⟩ := rfl
      have h2 : (⟨a + t.val, by omega⟩ : Fin m).succ = ⟨a + t.succ.val, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, h2, hgPath_spec t.castSucc, hgPath_spec t.succ] at ha_step
      exact ha_step
    have hg_start : isX (gPath 0) = true := by
      have ha_step := hadj ⟨a - 1, by omega⟩
      have h1 : (⟨a - 1, by omega⟩ : Fin m).castSucc = ⟨a - 1, by omega⟩ := rfl
      have h2 : (⟨a - 1, by omega⟩ : Fin m).succ = ⟨a + (0 : Fin (gLen + 1)).val, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, h2] at ha_step
      rcases hL ⟨a - 1, by omega⟩ (by dsimp; omega) with ⟨x, hx⟩
      rw [hx, hgPath_spec 0] at ha_step
      exact ha_step.2
    have hlem := lem_gadget gPath hg_inj hg_adj hg_start
    refine ⟨by omega, fun h12 hb1 v hv => ?_⟩
    have hlast := hlem.2 (by omega)
    have hidx : (⟨a + gLen, by omega⟩ : Fin (m + 1)) = ⟨b - 1, hb1⟩ := by
      ext; dsimp [gLen]; omega
    have hspec_last := hgPath_spec ⟨gLen, Nat.lt_succ_self gLen⟩
    rw [hidx, hv] at hspec_last
    cases hspec_last
    exact hlast
  have hno_gap : a = b → a = 0 ∨ b = m + 1 := by
    intro heq
    by_contra hne
    push Not at hne
    have hstep := hadj ⟨a - 1, by omega⟩
    have hzL : hZone (p (⟨a - 1, by omega⟩ : Fin m).castSucc) = 0 :=
      (hsL_iff _).mpr (by dsimp; omega)
    have hzR : hZone (p (⟨a - 1, by omega⟩ : Fin m).succ) = 2 := by
      rcases hR (⟨a - 1, by omega⟩ : Fin m).succ (by dsimp; omega) with ⟨y, hy⟩
      rw [hy]
      rfl
    exact hZone_no_L_to_R hstep hzL hzR
  exact ⟨a, b, hab, hbm, hL, hG, hR, ha_le, hba_le, hmb_le, hG_strict, hno_gap⟩

/-- Lemma 3.1(a): Every directed path in H_k has at most 28 vertices. -/
theorem block_all {k m : ℕ} (hk15 : 15 ≤ k) (hk28 : k ≤ 28)
    (p : Fin (m + 1) → HV k)
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, HAdj k (p i.castSucc) (p i.succ)) :
    m + 1 ≤ 28 := by
  rcases block_zone_bounds p hinj hadj with
    ⟨a, b, hab, hbm, _, _, _, ha_le, hba_le, hmb_le, hG_strict, hno_gap⟩
  by_cases ha0 : a = 0
  · omega
  · by_cases hab_eq : a = b
    · rcases hno_gap hab_eq with h0 | hfull
      · exact (ha0 h0).elim
      · omega
    · have h12 := (hG_strict (by omega) (by omega)).1
      omega

/-- Lemma 3.1(b): Every directed path in H_k ending at an in-neighbor of z has at most k - 1
    vertices. -/
theorem block_in {k m : ℕ} (hk15 : 15 ≤ k) (hk28 : k ≤ 28)
    (p : Fin (m + 1) → HV k)
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, HAdj k (p i.castSucc) (p i.succ))
    (hend : inNbrZ k (p ⟨m, Nat.lt_succ_self m⟩)) :
    m + 1 ≤ k - 1 := by
  rcases block_zone_bounds p hinj hadj with
    ⟨a, b, hab, hbm, _, hG, hR, ha_le, hba_le, _, hG_strict, _⟩
  have hbfull : b = m + 1 := by
    by_contra hlt
    rcases hR ⟨m, Nat.lt_succ_self m⟩ (by dsimp; omega) with ⟨y, hy⟩
    rw [hy] at hend
    exact hend
  by_cases ha0 : a = 0
  · omega
  · by_cases hab_eq : a = b
    · omega
    · have hg := hG_strict (by omega) (by omega)
      have hlt12 : b - a < 12 := by
        by_contra hge
        have h12 : b - a = 12 := by omega
        rcases hG ⟨m, Nat.lt_succ_self m⟩ (by dsimp; omega) (by dsimp; omega) with ⟨v, hv⟩
        have hbm1 : (⟨b - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
          ext; dsimp; omega
        rw [← hbm1] at hv
        have ht : isT v = true := hg.2 h12 (by omega) v hv
        rw [hbm1] at hv
        rw [hv] at hend
        simp [inNbrZ, ht] at hend
      omega

/-- Lemma 3.1(c): Every directed path in H_k starting at an out-neighbor of z has at most
    28 - k vertices. -/
theorem block_out {k m : ℕ} (_hk15 : 15 ≤ k) (_hk28 : k ≤ 28)
    (p : Fin (m + 1) → HV k)
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, HAdj k (p i.castSucc) (p i.succ))
    (hstart : outNbrZ k (p 0)) :
    m + 1 ≤ 28 - k := by
  rcases block_zone_bounds p hinj hadj with
    ⟨a, b, hab, hbm, hL, hG, _, _, _, hmb_le, _, _⟩
  have hb0 : b = 0 := by
    by_contra hpos
    by_cases ha0 : a = 0
    · rcases hG 0 (by simp; omega) (by simp; omega) with ⟨v, hv⟩
      rw [hv] at hstart
      exact hstart
    · rcases hL 0 (by simp; omega) with ⟨x, hx⟩
      rw [hx] at hstart
      exact hstart
  omega

/-- Witness 28-vertex directed path in H_k avoiding t_j (Lemma 3.1(d)). -/
def witnessH (k : ℕ) (hk15 : 15 ≤ k) (hk28 : k ≤ 28) (j : Fin 3) (i : Fin 28) : HV k :=
  if h1 : i.val < k - 12 then
    .l ⟨i.val, h1⟩
  else if h2 : i.val < k then
    .g (witnessG j ⟨i.val - (k - 12), by omega⟩)
  else
    .r ⟨i.val - k, by omega⟩

theorem witnessH_inj (k : ℕ) (hk15 : 15 ≤ k) (hk28 : k ≤ 28) (j : Fin 3) :
    Function.Injective (witnessH k hk15 hk28 j) := by
  intro a b hab
  unfold witnessH at hab
  by_cases ha1 : a.val < k - 12
  · by_cases hb1 : b.val < k - 12
    · simp only [ha1, hb1, dite_true, HV.l.injEq, Fin.mk.injEq] at hab
      exact Fin.ext hab
    · by_cases hb2 : b.val < k
      · simp only [ha1, hb1, hb2, dite_true, dite_false] at hab
        cases hab
      · simp only [ha1, hb1, hb2, dite_true, dite_false] at hab
        cases hab
  · by_cases ha2 : a.val < k
    · by_cases hb1 : b.val < k - 12
      · simp only [ha1, ha2, hb1, dite_true, dite_false] at hab
        cases hab
      · by_cases hb2 : b.val < k
        · simp only [ha1, ha2, hb1, hb2, dite_true, dite_false, HV.g.injEq] at hab
          have hv := congrArg Fin.val (witnessG_inj j hab)
          dsimp at hv
          exact Fin.ext (by omega)
        · simp only [ha1, ha2, hb1, hb2, dite_true, dite_false] at hab
          cases hab
    · by_cases hb1 : b.val < k - 12
      · simp only [ha1, ha2, hb1, dite_true, dite_false] at hab
        cases hab
      · by_cases hb2 : b.val < k
        · simp only [ha1, ha2, hb1, hb2, dite_true, dite_false] at hab
          cases hab
        · simp only [ha1, ha2, hb1, hb2, dite_false, HV.r.injEq, Fin.mk.injEq] at hab
          exact Fin.ext (by omega)

theorem witnessH_adj (k : ℕ) (hk15 : 15 ≤ k) (hk28 : k ≤ 28) (j : Fin 3)
    (i : Fin 27) :
    HAdj k (witnessH k hk15 hk28 j i.castSucc) (witnessH k hk15 hk28 j i.succ) := by
  unfold witnessH
  by_cases h1 : i.val + 1 < k - 12
  · have h0 : i.val < k - 12 := by omega
    simp [h0, h1, HAdj]
  · by_cases h2 : i.val < k - 12
    · have heq : i.val + 1 = k - 12 := by omega
      have hnext_lt : i.val + 1 < k := by omega
      have hidx0 : (⟨i.val + 1 - (k - 12), by omega⟩ : Fin 12) = 0 := by
        ext; dsimp; omega
      simp only [Fin.val_castSucc, Fin.val_succ, h2, dite_true, h1, dite_false, hnext_lt,
        HAdj, hidx0]
      exact ⟨heq, witnessG_start j⟩
    · by_cases h3 : i.val + 1 < k
      · have h0 : i.val < k := by omega
        have hnext_n1 : ¬ (i.val + 1 < k - 12) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h2, dite_false, h0, dite_true, hnext_n1,
          h3, HAdj]
        have hga := witnessG_adj j ⟨i.val - (k - 12), by omega⟩
        have hc1 : (⟨i.val - (k - 12), by omega⟩ : Fin 11).castSucc =
            ⟨i.val - (k - 12), by omega⟩ := rfl
        have hc2 : (⟨i.val - (k - 12), by omega⟩ : Fin 11).succ =
            ⟨i.val + 1 - (k - 12), by omega⟩ := by
          ext; dsimp; omega
        rwa [hc1, hc2] at hga
      · by_cases h4 : i.val < k
        · have heq : i.val + 1 = k := by omega
          have hnext_n1 : ¬ (i.val + 1 < k - 12) := by omega
          have hidx11 : (⟨i.val - (k - 12), by omega⟩ : Fin 12) = ⟨11, by decide⟩ := by
            ext; dsimp; omega
          simp only [Fin.val_castSucc, Fin.val_succ, h2, dite_false, h4, dite_true, hnext_n1,
            h3, HAdj, hidx11]
          exact ⟨witnessG_end j, by omega⟩
        · have hnext_n1 : ¬ (i.val + 1 < k - 12) := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h2, dite_false, h4, hnext_n1, h3, HAdj]
          omega

theorem witnessH_avoid (k : ℕ) (hk15 : 15 ≤ k) (hk28 : k ≤ 28) (j : Fin 3)
    (i : Fin 28) : witnessH k hk15 hk28 j i ≠ .g (.t j) := by
  unfold witnessH
  split_ifs with h1 h2
  · intro h; cases h
  · intro h
    exact witnessG_avoid j ⟨i.val - (k - 12), by omega⟩ (HV.g.inj h)
  · intro h; cases h

/-! ## Section 3: The 868-vertex oriented graph D_28 -/

/-- Block parameter k_i = max(i + 1, 28 - i) for 0 <= i < 28. -/
def kOf (idx : Fin 28) : ℕ :=
  max (idx.val + 1) (28 - idx.val)

theorem kOf_ge_15 (idx : Fin 28) : 15 ≤ kOf idx := by
  unfold kOf
  omega

theorem kOf_le_28 (idx : Fin 28) : kOf idx ≤ 28 := by
  unfold kOf
  omega

/-- Vertex set of D_28 (868 vertices). -/
abbrev DV : Type := Σ idx : Fin 28, Option (HV (kOf idx))

/-- Intra-block adjacency in F^idx (forward if idx >= 14, converse if idx < 14). -/
def sameBlockAdj (idx : Fin 28) (a b : Option (HV (kOf idx))) : Prop :=
  if 14 ≤ idx.val then FAdj (kOf idx) a b else FAdj (kOf idx) b a

theorem sameBlockAdj_irrefl (idx : Fin 28) (a : Option (HV (kOf idx))) :
    ¬ sameBlockAdj idx a a := by
  unfold sameBlockAdj
  split_ifs <;> exact FAdj_irrefl (kOf idx) a

/-- Directed adjacency of D_28. -/
def D28Adj (u v : DV) : Prop :=
  (∃ h : u.1 = v.1, sameBlockAdj v.1 (h ▸ u.2) v.2) ∨
  (u.1.val + 1 = v.1.val ∧ u.2 = none ∧ v.2 = none)

/-- The 868-vertex counterexample digraph D_28. -/
def D28 : Digraph DV where
  Adj := D28Adj

theorem D28_irrefl (u : DV) : ¬ D28.Adj u u := by
  rintro (⟨h, hadj⟩ | ⟨hval, _, _⟩)
  · exact sameBlockAdj_irrefl u.1 u.2 hadj
  · omega

theorem D28_adj_same (idx : Fin 28) (a b : Option (HV (kOf idx))) :
    D28.Adj ⟨idx, a⟩ ⟨idx, b⟩ ↔ sameBlockAdj idx a b := by
  constructor
  · rintro (⟨h, hadj⟩ | ⟨hval, _, _⟩)
    · exact hadj
    · dsimp at hval
      omega
  · intro hadj
    exact Or.inl ⟨rfl, hadj⟩

theorem D28_adj_none_none (i j : Fin 28) :
    D28.Adj ⟨i, none⟩ ⟨j, none⟩ ↔ i.val + 1 = j.val := by
  constructor
  · rintro (⟨h, hadj⟩ | ⟨hval, _, _⟩)
    · dsimp at h hadj
      cases h
      exact (sameBlockAdj_irrefl i none hadj).elim
    · exact hval
  · intro hval
    exact Or.inr ⟨hval, rfl, rfl⟩

theorem D28_adj_non_none_fst {u v : DV} (h : D28.Adj u v)
    (hne : u.2 ≠ none ∨ v.2 ≠ none) : u.1 = v.1 := by
  rcases h with ⟨heq, _⟩ | ⟨_, hu, hv⟩
  · exact heq
  · rcases hne with h1 | h2
    · exact (h1 hu).elim
    · exact (h2 hv).elim

/-- Reversing a path turns arcs in the converse orientation into forward arcs. -/
theorem rev_inj {α : Type*} {m : ℕ} {f : Fin (m + 1) → α}
    (hf : Function.Injective f) :
    Function.Injective (fun i : Fin (m + 1) => f i.rev) :=
  hf.comp Fin.rev_injective

theorem rev_adj {α : Type*} {R : α → α → Prop} {m : ℕ} {f : Fin (m + 1) → α}
    (hadj : ∀ i : Fin m, R (f i.succ) (f i.castSucc)) :
    ∀ i : Fin m, R (f i.castSucc.rev) (f i.succ.rev) := by
  intro i
  let j : Fin m := i.rev
  have hj1 : j.succ = i.castSucc.rev := by
    ext
    simp [j, Fin.val_rev]
    omega
  have hj2 : j.castSucc = i.succ.rev := by
    ext
    simp [j, Fin.val_rev]
  rw [← hj1, ← hj2]
  exact hadj j

/-- Lemma 4.1(a): Every path inside H^idx has at most 28 vertices. -/
theorem Hi_all (idx : Fin 28) {m : ℕ} (p : Fin (m + 1) → HV (kOf idx))
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, sameBlockAdj idx (some (p i.castSucc)) (some (p i.succ))) :
    m + 1 ≤ 28 := by
  by_cases hdir : 14 ≤ idx.val
  · have hadj' : ∀ i : Fin m, HAdj (kOf idx) (p i.castSucc) (p i.succ) := by
      intro i
      have h := hadj i
      simpa [sameBlockAdj, hdir, FAdj] using h
    exact block_all (kOf_ge_15 idx) (kOf_le_28 idx) p hinj hadj'
  · have hadj_rev : ∀ i : Fin m, HAdj (kOf idx) (p i.succ) (p i.castSucc) := by
      intro i
      have h := hadj i
      simpa [sameBlockAdj, hdir, FAdj] using h
    exact block_all (kOf_ge_15 idx) (kOf_le_28 idx)
      (fun i => p i.rev) (rev_inj hinj) (rev_adj hadj_rev)

/-- Lemma 4.1(b): Every path in H^idx ending at an in-neighbor of z_idx has at most
    idx.val vertices. -/
theorem Hi_in (idx : Fin 28) {m : ℕ} (p : Fin (m + 1) → HV (kOf idx))
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, sameBlockAdj idx (some (p i.castSucc)) (some (p i.succ)))
    (hend : sameBlockAdj idx (some (p ⟨m, Nat.lt_succ_self m⟩)) none) :
    m + 1 ≤ idx.val := by
  by_cases hdir : 14 ≤ idx.val
  · have hk : kOf idx = idx.val + 1 := by unfold kOf; omega
    have hadj' : ∀ i : Fin m, HAdj (kOf idx) (p i.castSucc) (p i.succ) := by
      intro i; simpa [sameBlockAdj, hdir, FAdj] using hadj i
    have hend' : inNbrZ (kOf idx) (p ⟨m, Nat.lt_succ_self m⟩) := by
      simpa [sameBlockAdj, hdir, FAdj] using hend
    have hle := block_in (kOf_ge_15 idx) (kOf_le_28 idx) p hinj hadj' hend'
    omega
  · have hk : kOf idx = 28 - idx.val := by unfold kOf; omega
    have hadj_rev : ∀ i : Fin m, HAdj (kOf idx) (p i.succ) (p i.castSucc) := by
      intro i; simpa [sameBlockAdj, hdir, FAdj] using hadj i
    have hstart' : outNbrZ (kOf idx) (p (0 : Fin (m + 1)).rev) := by
      have h0rev : (0 : Fin (m + 1)).rev = ⟨m, Nat.lt_succ_self m⟩ := by
        ext; simp
      rw [h0rev]
      simpa [sameBlockAdj, hdir, FAdj] using hend
    have hle := block_out (kOf_ge_15 idx) (kOf_le_28 idx)
      (fun i => p i.rev) (rev_inj hinj) (rev_adj hadj_rev) hstart'
    omega

/-- Lemma 4.1(c): Every path in H^idx starting at an out-neighbor of z_idx has at most
    27 - idx.val vertices. -/
theorem Hi_out (idx : Fin 28) {m : ℕ} (p : Fin (m + 1) → HV (kOf idx))
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, sameBlockAdj idx (some (p i.castSucc)) (some (p i.succ)))
    (hstart : sameBlockAdj idx none (some (p 0))) :
    m + 1 ≤ 27 - idx.val := by
  by_cases hdir : 14 ≤ idx.val
  · have hk : kOf idx = idx.val + 1 := by unfold kOf; omega
    have hadj' : ∀ i : Fin m, HAdj (kOf idx) (p i.castSucc) (p i.succ) := by
      intro i; simpa [sameBlockAdj, hdir, FAdj] using hadj i
    have hstart' : outNbrZ (kOf idx) (p 0) := by
      simpa [sameBlockAdj, hdir, FAdj] using hstart
    have hle := block_out (kOf_ge_15 idx) (kOf_le_28 idx) p hinj hadj' hstart'
    omega
  · have hk : kOf idx = 28 - idx.val := by unfold kOf; omega
    have hadj_rev : ∀ i : Fin m, HAdj (kOf idx) (p i.succ) (p i.castSucc) := by
      intro i; simpa [sameBlockAdj, hdir, FAdj] using hadj i
    have hend' : inNbrZ (kOf idx) (p (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev) := by
      have hmrev : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev = 0 := by
        ext; simp [Fin.val_rev]
      rw [hmrev]
      simpa [sameBlockAdj, hdir, FAdj] using hstart
    have hle := block_in (kOf_ge_15 idx) (kOf_le_28 idx)
      (fun i => p i.rev) (rev_inj hinj) (rev_adj hadj_rev) hend'
    omega

/-- Lemma 4.1(d): For every idx and every j in Fin 3, H^idx - t_j contains a 28-vertex
    directed path in D_28. -/
theorem Hi_wit (idx : Fin 28) (j : Fin 3) :
    ∃ q : Fin 28 → DV,
      IsDirectedPath D28 q ∧
      ∀ a : Fin 28, ∃ v : HV (kOf idx), q a = ⟨idx, some v⟩ ∧ v ≠ .g (.t j) := by
  let w := witnessH (kOf idx) (kOf_ge_15 idx) (kOf_le_28 idx) j
  by_cases hdir : 14 ≤ idx.val
  · refine ⟨fun a => ⟨idx, some (w a)⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have hsome : some (w a) = some (w b) := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
      exact witnessH_inj _ _ _ j (Option.some.inj hsome)
    · intro i
      rw [D28_adj_same]
      simpa [sameBlockAdj, hdir, FAdj] using witnessH_adj _ _ _ j i
    · intro a
      exact ⟨w a, rfl, witnessH_avoid _ _ _ j a⟩
  · refine ⟨fun a => ⟨idx, some (w a.rev)⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have hsome : some (w a.rev) = some (w b.rev) := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
      exact Fin.rev_injective (witnessH_inj _ _ _ j (Option.some.inj hsome))
    · intro i
      rw [D28_adj_same]
      simp only [sameBlockAdj, hdir, ite_false, FAdj]
      have hrev := witnessH_adj (kOf idx) (kOf_ge_15 idx) (kOf_le_28 idx) j i.rev
      have h1 : i.rev.castSucc = i.succ.rev := by
        ext; simp [Fin.val_rev]
      have h2 : i.rev.succ = i.castSucc.rev := by
        ext; simp [Fin.val_rev]; omega
      rwa [h1, h2] at hrev
    · intro a
      exact ⟨w a.rev, rfl, witnessH_avoid _ _ _ j a.rev⟩

/-- Helper: contiguous non-none segment of a directed path in D_28 stays in a single block. -/
theorem seg_same_block {m : ℕ} {p : Fin (m + 1) → DV}
    (hadj : ∀ i : Fin m, D28.Adj (p i.castSucc) (p i.succ))
    {lo hi : ℕ} (hhi : hi ≤ m + 1) (hne : ∀ t : Fin (m + 1), lo ≤ t.val → t.val < hi → (p t).2 ≠ none)
    {a b : Fin (m + 1)} (ha1 : lo ≤ a.val) (ha2 : a.val < hi)
    (hb1 : lo ≤ b.val) (hb2 : b.val < hi) :
    (p a).1 = (p b).1 := by
  have hstep : ∀ d : ℕ, ∀ (x : Fin (m + 1)),
      lo ≤ x.val → ∀ (hx2 : x.val + d < hi),
      (p x).1 = (p ⟨x.val + d, by omega⟩).1 := by
    intro d
    induction d with
    | zero => intro x _ _; rfl
    | succ d ih =>
      intro x hx1 hx2
      have h1 := ih x hx1 (by omega)
      have ha_step := hadj ⟨x.val + d, by omega⟩
      have hne_cur : (p (⟨x.val + d, by omega⟩ : Fin m).castSucc).2 ≠ none :=
        hne _ (by dsimp; omega) (by dsimp; omega)
      have h2 := D28_adj_non_none_fst ha_step (Or.inl hne_cur)
      exact h1.trans h2
  by_cases hle : a.val ≤ b.val
  · have h := hstep (b.val - a.val) a ha1 (by omega)
    have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by
      ext; dsimp; omega
    rwa [hb_eq] at h
  · have h := hstep (a.val - b.val) b hb1 (by omega)
    have ha_eq : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (m + 1)) = a := by
      ext; dsimp; omega
    rw [ha_eq] at h
    exact h.symm

/-- Extract a block-local HV path from a non-none contiguous interval of a D_28 path. -/
theorem extract_block_path {m : ℕ} {p : Fin (m + 1) → DV}
    (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, D28.Adj (p i.castSucc) (p i.succ))
    (lo len : ℕ) (hlen_pos : 0 < len) (hbound : lo + len ≤ m + 1)
    (idx : Fin 28)
    (hblk : ∀ t : Fin (m + 1), lo ≤ t.val → t.val < lo + len → (p t).1 = idx)
    (hne : ∀ t : Fin (m + 1), lo ≤ t.val → t.val < lo + len → (p t).2 ≠ none) :
    ∃ q : Fin len → HV (kOf idx),
      Function.Injective q ∧
      (∀ t : Fin len, p ⟨lo + t.val, by omega⟩ = ⟨idx, some (q t)⟩) ∧
      (∀ t : Fin (len - 1),
        sameBlockAdj idx (some (q ⟨t.val, by omega⟩)) (some (q ⟨t.val + 1, by omega⟩))) := by
  have hval : ∀ t : Fin len, ∃ v : HV (kOf idx), p ⟨lo + t.val, by omega⟩ = ⟨idx, some v⟩ := by
    intro t
    have h1 := hblk ⟨lo + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h2 := hne ⟨lo + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rcases hp : p ⟨lo + t.val, by omega⟩ with ⟨i, opt⟩
    rw [hp] at h1 h2
    dsimp at h1 h2
    subst h1
    cases opt with
    | none => exact (h2 rfl).elim
    | some v => exact ⟨v, rfl⟩
  refine ⟨fun t => (hval t).choose, ?_, fun t => (hval t).choose_spec, ?_⟩
  · intro s t hst
    dsimp only at hst
    have hp : p ⟨lo + s.val, by omega⟩ = p ⟨lo + t.val, by omega⟩ := by
      rw [(hval s).choose_spec, (hval t).choose_spec, hst]
    have hv := congrArg Fin.val (hinj hp)
    dsimp at hv
    exact Fin.ext (by omega)
  · intro t
    have ha_step := hadj ⟨lo + t.val, by omega⟩
    have hc1 : (⟨lo + t.val, by omega⟩ : Fin m).castSucc = ⟨lo + t.val, by omega⟩ := rfl
    have hc2 : (⟨lo + t.val, by omega⟩ : Fin m).succ = ⟨lo + (t.val + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hc1, hc2, (hval ⟨t.val, by omega⟩).choose_spec,
      (hval ⟨t.val + 1, by omega⟩).choose_spec] at ha_step
    exact (D28_adj_same idx _ _).mp ha_step

/-- Lemma 4.2: Every directed path in D_28 has at most 27 arcs (28 vertices). -/
theorem lem_lambda {m : ℕ} (p : Fin (m + 1) → DV) (hp : IsDirectedPath D28 p) :
    m ≤ 27 := by
  classical
  rcases hp with ⟨hinj, hadj⟩
  let sZ : Finset (Fin (m + 1)) := Finset.univ.filter (fun t => (p t).2 = none)
  by_cases hsZ : sZ.Nonempty
  · -- Case 2: p visits at least one spine vertex z_i
    let amin : Fin (m + 1) := sZ.min' hsZ
    let amax : Fin (m + 1) := sZ.max' hsZ
    have hamin_mem : amin ∈ sZ := Finset.min'_mem sZ hsZ
    have hamax_mem : amax ∈ sZ := Finset.max'_mem sZ hsZ
    have hamin_none : (p amin).2 = none := (Finset.mem_filter.mp hamin_mem).2
    have hamax_none : (p amax).2 = none := (Finset.mem_filter.mp hamax_mem).2
    have hle_mm : amin.val ≤ amax.val := Finset.min'_le sZ amax hamax_mem
    have hlt_amin : ∀ t : Fin (m + 1), t.val < amin.val → (p t).2 ≠ none := by
      intro t ht hnone
      have hmem : t ∈ sZ := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnone⟩
      have hge := Finset.min'_le sZ t hmem
      omega
    have hgt_amax : ∀ t : Fin (m + 1), amax.val < t.val → (p t).2 ≠ none := by
      intro t ht hnone
      have hmem : t ∈ sZ := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnone⟩
      have hle := Finset.le_max' sZ t hmem
      omega
    -- All vertices between amin and amax are spine vertices
    have hmid_none : ∀ t : Fin (m + 1), amin.val ≤ t.val → t.val ≤ amax.val →
        (p t).2 = none := by
      by_contra hbad
      push Not at hbad
      let badSet : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun t => amin.val ≤ t.val ∧ t.val ≤ amax.val ∧ (p t).2 ≠ none)
      have hbad_ne : badSet.Nonempty := by
        rcases hbad with ⟨t, h1, h2, h3⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2, h3⟩⟩
      let b0 := badSet.min' hbad_ne
      have hb0_mem := Finset.mem_filter.mp (Finset.min'_mem badSet hbad_ne)
      have hb0_ne : (p b0).2 ≠ none := hb0_mem.2.2.2
      have hb0_gt : amin.val < b0.val := by
        have h1 : amin.val ≤ b0.val := hb0_mem.2.1
        by_contra hle
        have heq : b0 = amin := Fin.ext (by omega)
        exact hb0_ne (by rw [heq]; exact hamin_none)
      have hb0_lt : b0.val < amax.val := by
        have h2 : b0.val ≤ amax.val := hb0_mem.2.2.1
        by_contra hge
        have heq : b0 = amax := Fin.ext (by omega)
        exact hb0_ne (by rw [heq]; exact hamax_none)
      have hb0_prev_none : (p ⟨b0.val - 1, by omega⟩).2 = none := by
        by_contra hne
        have hmem : (⟨b0.val - 1, by omega⟩ : Fin (m + 1)) ∈ badSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hne⟩
        have hge : b0.val ≤ b0.val - 1 := Finset.min'_le badSet _ hmem
        omega
      let afterSet : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun t => b0.val < t.val ∧ (p t).2 = none)
      have hafter_ne : afterSet.Nonempty :=
        ⟨amax, Finset.mem_filter.mpr ⟨Finset.mem_univ amax, hb0_lt, hamax_none⟩⟩
      let c0 := afterSet.min' hafter_ne
      have hc0_mem := Finset.mem_filter.mp (Finset.min'_mem afterSet hafter_ne)
      have hc0_gt : b0.val < c0.val := hc0_mem.2.1
      have hc0_none : (p c0).2 = none := hc0_mem.2.2
      have hseg_ne : ∀ t : Fin (m + 1), b0.val ≤ t.val → t.val < c0.val → (p t).2 ≠ none := by
        intro t ht1 ht2 hnone
        by_cases heq : t.val = b0.val
        · have : t = b0 := Fin.ext heq
          rw [this] at hnone
          exact hb0_ne hnone
        · have hmem : t ∈ afterSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega, hnone⟩
          have hge := Finset.min'_le afterSet t hmem
          omega
      have hsame_ends : (p b0).1 = (p ⟨c0.val - 1, by omega⟩).1 :=
        seg_same_block hadj (by omega) hseg_ne le_rfl hc0_gt (by dsimp; omega) (by dsimp; omega)
      have hstep_in := hadj ⟨b0.val - 1, by omega⟩
      have hfst_in : (p ⟨b0.val - 1, by omega⟩).1 = (p b0).1 := by
        have hc1 : (⟨b0.val - 1, by omega⟩ : Fin m).castSucc = ⟨b0.val - 1, by omega⟩ := rfl
        have hc2 : (⟨b0.val - 1, by omega⟩ : Fin m).succ = b0 := by
          ext; dsimp; omega
        rw [hc1, hc2] at hstep_in
        exact D28_adj_non_none_fst hstep_in (Or.inr hb0_ne)
      have hstep_out := hadj ⟨c0.val - 1, by omega⟩
      have hfst_out : (p ⟨c0.val - 1, by omega⟩).1 = (p c0).1 := by
        have hc1 : (⟨c0.val - 1, by omega⟩ : Fin m).castSucc = ⟨c0.val - 1, by omega⟩ := rfl
        have hc2 : (⟨c0.val - 1, by omega⟩ : Fin m).succ = c0 := by
          ext; dsimp; omega
        rw [hc1, hc2] at hstep_out
        exact D28_adj_non_none_fst hstep_out
          (Or.inl (hseg_ne _ (by dsimp; omega) (by dsimp; omega)))
      have heq_p : p ⟨b0.val - 1, by omega⟩ = p c0 := by
        rcases hp1 : p ⟨b0.val - 1, by omega⟩ with ⟨i1, o1⟩
        rcases hp2 : p c0 with ⟨i2, o2⟩
        rw [hp1] at hb0_prev_none hfst_in
        rw [hp2] at hc0_none hfst_out
        dsimp at hb0_prev_none hfst_in hc0_none hfst_out
        subst hb0_prev_none; subst hc0_none
        have hi : i1 = i2 := hfst_in.trans (hsame_ends.trans hfst_out)
        subst hi
        rfl
      have hidx_eq := congrArg Fin.val (hinj heq_p)
      dsimp at hidx_eq
      omega
    -- Spine indices advance by +1 at every step from amin to amax
    have hspine_step : ∀ d : ℕ, ∀ (hd : amin.val + d ≤ amax.val),
        (p ⟨amin.val + d, by omega⟩).1.val = (p amin).1.val + d := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep := hadj ⟨amin.val + d, by omega⟩
        have hc1 : (⟨amin.val + d, by omega⟩ : Fin m).castSucc =
            ⟨amin.val + d, by omega⟩ := rfl
        have hc2 : (⟨amin.val + d, by omega⟩ : Fin m).succ =
            ⟨amin.val + d + 1, by omega⟩ := rfl
        rw [hc1, hc2] at hstep
        have hn1 := hmid_none ⟨amin.val + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hn2 := hmid_none ⟨amin.val + d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rcases hp1 : p ⟨amin.val + d, by omega⟩ with ⟨i1, o1⟩
        rcases hp2 : p ⟨amin.val + d + 1, by omega⟩ with ⟨i2, o2⟩
        rw [hp1] at hn1 hprev hstep
        rw [hp2] at hn2 hstep
        dsimp at hn1 hn2 hprev
        subst hn1; subst hn2
        have hinc := (D28_adj_none_none i1 i2).mp hstep
        dsimp
        omega
    have hmid_len : amax.val - amin.val = (p amax).1.val - (p amin).1.val ∧
        (p amin).1.val ≤ (p amax).1.val := by
      have h := hspine_step (amax.val - amin.val) (by omega)
      have hidx : (⟨amin.val + (amax.val - amin.val), by omega⟩ : Fin (m + 1)) = amax := by
        ext; dsimp; omega
      rw [hidx] at h
      omega
    -- Prefix bound: amin.val <= (p amin).1.val
    have hpre_bound : amin.val ≤ (p amin).1.val := by
      by_cases h0 : amin.val = 0
      · omega
      · have hstep_in := hadj ⟨amin.val - 1, by omega⟩
        have hc1 : (⟨amin.val - 1, by omega⟩ : Fin m).castSucc = ⟨amin.val - 1, by omega⟩ := rfl
        have hc2 : (⟨amin.val - 1, by omega⟩ : Fin m).succ = amin := by
          ext; dsimp; omega
        rw [hc1, hc2] at hstep_in
        have hlast_fst : (p ⟨amin.val - 1, by omega⟩).1 = (p amin).1 :=
          D28_adj_non_none_fst hstep_in (Or.inl (hlt_amin _ (by dsimp; omega)))
        have hblk : ∀ t : Fin (m + 1), 0 ≤ t.val → t.val < 0 + amin.val →
            (p t).1 = (p amin).1 := by
          intro t _ ht
          have hs := seg_same_block hadj (lo := 0) (hi := amin.val) (by omega)
            (fun u _ hu => hlt_amin u hu)
            (a := t) (b := ⟨amin.val - 1, by omega⟩)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) (by dsimp; omega)
          exact hs.trans hlast_fst
        rcases extract_block_path hinj hadj 0 amin.val (by omega) (by omega) (p amin).1
          hblk (fun t _ ht => hlt_amin t (by omega)) with ⟨q, hq_inj, hq_spec, hq_adj⟩
        let plen := amin.val - 1
        have hplen : plen + 1 = amin.val := by omega
        let q' : Fin (plen + 1) → HV (kOf (p amin).1) := fun t => q ⟨t.val, by omega⟩
        have hq'_inj : Function.Injective q' := by
          intro a b hab
          have := congrArg Fin.val (hq_inj hab)
          exact Fin.ext this
        have hq'_adj : ∀ t : Fin plen,
            sameBlockAdj (p amin).1 (some (q' t.castSucc)) (some (q' t.succ)) :=
          fun t => hq_adj ⟨t.val, by omega⟩
        have hq'_end : sameBlockAdj (p amin).1 (some (q' ⟨plen, Nat.lt_succ_self plen⟩)) none := by
          have hs := hq_spec ⟨plen, by omega⟩
          have hidx_eq : (⟨0 + plen, by omega⟩ : Fin (m + 1)) = ⟨amin.val - 1, by omega⟩ := by
            ext; dsimp [plen]; omega
          rw [hidx_eq] at hs
          rw [hs] at hstep_in
          have hpa_eq : ∀ (x : DV) (hx : x.2 = none) (v : HV (kOf x.1)),
              D28.Adj ⟨x.1, some v⟩ x → sameBlockAdj x.1 (some v) none := by
            rintro ⟨i, o⟩ hx v h1
            dsimp at hx h1 ⊢
            subst hx
            exact (D28_adj_same i (some v) none).mp h1
          exact hpa_eq (p amin) hamin_none (q ⟨plen, by omega⟩) hstep_in
        have hle := Hi_in (p amin).1 q' hq'_inj hq'_adj hq'_end
        omega
    -- Suffix bound: m - amax.val <= 27 - (p amax).1.val
    have hsuf_bound : m - amax.val ≤ 27 - (p amax).1.val := by
      by_cases h0 : amax.val = m
      · have := (p amax).1.isLt
        omega
      · have hstep_out := hadj ⟨amax.val, by omega⟩
        have hc1 : (⟨amax.val, by omega⟩ : Fin m).castSucc = amax := by
          ext; rfl
        have hc2 : (⟨amax.val, by omega⟩ : Fin m).succ = ⟨amax.val + 1, by omega⟩ := rfl
        rw [hc1, hc2] at hstep_out
        have hfirst_fst : (p ⟨amax.val + 1, by omega⟩).1 = (p amax).1 :=
          (D28_adj_non_none_fst hstep_out (Or.inr (hgt_amax _ (by dsimp; omega)))).symm
        have hblk : ∀ t : Fin (m + 1), amax.val + 1 ≤ t.val →
            t.val < (amax.val + 1) + (m - amax.val) → (p t).1 = (p amax).1 := by
          intro t ht1 ht2
          have hs := seg_same_block hadj (lo := amax.val + 1) (hi := m + 1) le_rfl
            (fun u hu1 _ => hgt_amax u (by omega))
            (a := t) (b := ⟨amax.val + 1, by omega⟩)
            ht1 (by omega) (by dsimp; omega) (by dsimp; omega)
          exact hs.trans hfirst_fst
        rcases extract_block_path hinj hadj (amax.val + 1) (m - amax.val) (by omega) (by omega)
          (p amax).1 hblk (fun t ht1 _ => hgt_amax t (by omega)) with
          ⟨q, hq_inj, hq_spec, hq_adj⟩
        let slen := m - amax.val - 1
        have hslen : slen + 1 = m - amax.val := by omega
        let q' : Fin (slen + 1) → HV (kOf (p amax).1) := fun t => q ⟨t.val, by omega⟩
        have hq'_inj : Function.Injective q' := by
          intro a b hab
          have := congrArg Fin.val (hq_inj hab)
          exact Fin.ext this
        have hq'_adj : ∀ t : Fin slen,
            sameBlockAdj (p amax).1 (some (q' t.castSucc)) (some (q' t.succ)) :=
          fun t => hq_adj ⟨t.val, by omega⟩
        have hq'_start : sameBlockAdj (p amax).1 none (some (q' 0)) := by
          have hs := hq_spec ⟨0, by omega⟩
          have hidx_eq : (⟨amax.val + 1 + 0, by omega⟩ : Fin (m + 1)) =
              ⟨amax.val + 1, by omega⟩ := rfl
          rw [hidx_eq] at hs
          rw [hs] at hstep_out
          have hpa_eq : ∀ (x : DV) (hx : x.2 = none) (v : HV (kOf x.1)),
              D28.Adj x ⟨x.1, some v⟩ → sameBlockAdj x.1 none (some v) := by
            rintro ⟨i, o⟩ hx v h1
            dsimp at hx h1 ⊢
            subst hx
            exact (D28_adj_same i none (some v)).mp h1
          exact hpa_eq (p amax) hamax_none (q ⟨0, by omega⟩) hstep_out
        have hle := Hi_out (p amax).1 q' hq'_inj hq'_adj hq'_start
        omega
    omega
  · -- Case 1: p avoids all spine vertices, so p stays in a single H^idx
    have hne : ∀ t : Fin (m + 1), (p t).2 ≠ none := by
      intro t hnone
      exact hsZ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnone⟩⟩
    have hblk : ∀ t : Fin (m + 1), 0 ≤ t.val → t.val < 0 + (m + 1) → (p t).1 = (p 0).1 := by
      intro t _ ht
      exact seg_same_block hadj (lo := 0) (hi := m + 1) le_rfl (fun u _ _ => hne u)
        (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_lt_succ m)
    rcases extract_block_path hinj hadj 0 (m + 1) (Nat.zero_lt_succ m) (by omega)
      (p 0).1 hblk (fun t _ _ => hne t) with ⟨q, hq_inj, _, hq_adj⟩
    have hq_adj' : ∀ t : Fin m, sameBlockAdj (p 0).1 (some (q t.castSucc)) (some (q t.succ)) :=
      fun t => hq_adj t
    have hle := Hi_all (p 0).1 q hq_inj hq_adj'
    omega

/-- The 28-vertex spine path z_0 -> z_1 -> ... -> z_27 in D_28. -/
def spinePath : Fin 28 → DV := fun idx => ⟨idx, none⟩

theorem spinePath_isDirectedPath : IsDirectedPath D28 spinePath := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact congrArg Sigma.fst hab
  · intro i
    exact (D28_adj_none_none i.castSucc i.succ).mpr rfl

/-- No stable set in D_28 meets every longest directed path (Theorem 1.2 for l = 28). -/
theorem D28_no_stable_transversal :
    ¬ ∃ S : Set DV, S.Pairwise (fun u v => ¬ D28.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → DV), IsDirectedPath D28 p →
        (∀ (m : ℕ) (q : Fin (m + 1) → DV), IsDirectedPath D28 q → m ≤ n) →
        ∃ i, p i ∈ S := by
  rintro ⟨S, hstable, hmeet⟩
  have hmax27 : ∀ (m : ℕ) (q : Fin (m + 1) → DV), IsDirectedPath D28 q → m ≤ 27 :=
    fun _ q hq => lem_lambda q hq
  -- S must meet the spine path
  rcases hmeet 27 spinePath spinePath_isDirectedPath hmax27 with ⟨idx, hz_in⟩
  dsimp [spinePath] at hz_in
  -- Every vertex of H^idx in S must lie in the triangle T^idx
  have hsubT : ∀ v : HV (kOf idx), (⟨idx, some v⟩ : DV) ∈ S → ∃ j : Fin 3, v = .g (.t j) := by
    intro v hv_in
    rcases FAdj_z_covers (kOf idx) v with hT | h1 | h2
    · exact hT
    · exfalso
      by_cases hdir : 14 ≤ idx.val
      · have hadj : D28.Adj ⟨idx, some v⟩ ⟨idx, none⟩ := by
          rw [D28_adj_same]; simpa [sameBlockAdj, hdir] using h1
        exact hstable hv_in hz_in (by simp) hadj
      · have hadj : D28.Adj ⟨idx, none⟩ ⟨idx, some v⟩ := by
          rw [D28_adj_same]; simpa [sameBlockAdj, hdir] using h1
        exact hstable hz_in hv_in (by simp) hadj
    · exfalso
      by_cases hdir : 14 ≤ idx.val
      · have hadj : D28.Adj ⟨idx, none⟩ ⟨idx, some v⟩ := by
          rw [D28_adj_same]; simpa [sameBlockAdj, hdir] using h2
        exact hstable hz_in hv_in (by simp) hadj
      · have hadj : D28.Adj ⟨idx, some v⟩ ⟨idx, none⟩ := by
          rw [D28_adj_same]; simpa [sameBlockAdj, hdir] using h2
        exact hstable hv_in hz_in (by simp) hadj
  -- Since T^idx is a directed triangle, S meets T^idx in at most one vertex
  have hatMostOne : ∃ j0 : Fin 3, ∀ j : Fin 3,
      (⟨idx, some (.g (.t j))⟩ : DV) ∈ S → j = j0 := by
    by_cases hEX : ∃ j0 : Fin 3, (⟨idx, some (.g (.t j0))⟩ : DV) ∈ S
    · rcases hEX with ⟨j0, hj0⟩
      refine ⟨j0, fun j hj => ?_⟩
      by_contra hne
      have hdv_ne : (⟨idx, some (.g (.t j))⟩ : DV) ≠ ⟨idx, some (.g (.t j0))⟩ := by
        intro heq
        have hsome : some (.g (.t j) : HV (kOf idx)) = some (.g (.t j0)) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        exact hne (GV.t.inj (HV.g.inj (Option.some.inj hsome)))
      rcases triangle_adj j j0 hne with ha | hb
      · by_cases hdir : 14 ≤ idx.val
        · have hadj : D28.Adj ⟨idx, some (.g (.t j))⟩ ⟨idx, some (.g (.t j0))⟩ := by
            rw [D28_adj_same]; simpa [sameBlockAdj, hdir, FAdj, HAdj] using ha
          exact hstable hj hj0 hdv_ne hadj
        · have hadj : D28.Adj ⟨idx, some (.g (.t j0))⟩ ⟨idx, some (.g (.t j))⟩ := by
            rw [D28_adj_same]; simpa [sameBlockAdj, hdir, FAdj, HAdj] using ha
          exact hstable hj0 hj hdv_ne.symm hadj
      · by_cases hdir : 14 ≤ idx.val
        · have hadj : D28.Adj ⟨idx, some (.g (.t j0))⟩ ⟨idx, some (.g (.t j))⟩ := by
            rw [D28_adj_same]; simpa [sameBlockAdj, hdir, FAdj, HAdj] using hb
          exact hstable hj0 hj hdv_ne.symm hadj
        · have hadj : D28.Adj ⟨idx, some (.g (.t j))⟩ ⟨idx, some (.g (.t j0))⟩ := by
            rw [D28_adj_same]; simpa [sameBlockAdj, hdir, FAdj, HAdj] using hb
          exact hstable hj hj0 hdv_ne hadj
    · push Not at hEX
      exact ⟨0, fun j hj => (hEX j hj).elim⟩
  rcases hatMostOne with ⟨j0, hj0⟩
  -- Pick the 28-vertex witness path in H^idx avoiding t_{j0}
  rcases Hi_wit idx j0 with ⟨Q, hQ_path, hQ_mem⟩
  rcases hmeet 27 Q hQ_path hmax27 with ⟨a, ha_in⟩
  rcases hQ_mem a with ⟨v, hv_eq, hv_ne⟩
  rw [hv_eq] at ha_in
  rcases hsubT v ha_in with ⟨j, rfl⟩
  have heqj : j = j0 := hj0 j ha_in
  subst heqj
  exact hv_ne rfl

/-- Universe-lifted copy of D_28 in any universe u. -/
def D28Lift.{u} : Digraph (ULift.{u} DV) where
  Adj x y := D28.Adj x.down y.down

theorem D28Lift_disproof.{u} :
    ¬ (∀ {V : Type u} [Finite V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
      ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
        ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
          (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
          ∃ i, p i ∈ S) := by
  intro hmain
  have _ : ∀ idx : Fin 28, Finite (Option (HV (kOf idx))) := fun idx =>
    Finite.of_equiv (HV (kOf idx) ⊕ Unit) (Equiv.optionEquivSumPUnit _).symm
  have _ : Finite DV := inferInstance
  have _ : Finite (ULift.{u} DV) := Finite.of_equiv DV Equiv.ulift.symm
  have hloopless : ∀ v : ULift.{u} DV, ¬ D28Lift.{u}.Adj v v :=
    fun v => D28_irrefl v.down
  rcases hmain D28Lift.{u} hloopless with ⟨S, hstable, hmeet⟩
  apply D28_no_stable_transversal
  refine ⟨ULift.up ⁻¹' S, ?_, ?_⟩
  · intro a ha b hb hne hadj
    have hne' : ULift.up.{u} a ≠ ULift.up.{u} b := fun h => hne (congrArg ULift.down h)
    exact hstable ha hb hne' hadj
  · intro n p hp hmax
    let p' : Fin (n + 1) → ULift.{u} DV := fun i => ULift.up (p i)
    have hp' : IsDirectedPath D28Lift.{u} p' :=
      ⟨ULift.up_injective.comp hp.1, hp.2⟩
    have hmax' : ∀ (m : ℕ) (q : Fin (m + 1) → ULift.{u} DV),
        IsDirectedPath D28Lift.{u} q → m ≤ n := by
      intro m q hq
      have hq' : IsDirectedPath D28 (fun i => (q i).down) :=
        ⟨ULift.down_injective.comp hq.1, hq.2⟩
      exact hmax m (fun i => (q i).down) hq'
    rcases hmeet n p' hp' hmax' with ⟨i, hi⟩
    exact ⟨i, hi⟩

end OMA.P_opg_stable_set_meeting_all_longest_directed_paths

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_stable_set_meeting_all_longest_directed_paths.main) :=
  OMA.P_opg_stable_set_meeting_all_longest_directed_paths.D28Lift_disproof
