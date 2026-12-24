import OMAStatements.S_sync_aperiodic_strong_n_1
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reduction R1 for sync-aperiodic-strong-n-1

Reduces the reset threshold bound `n - 1` for strongly connected aperiodic automata
to three hypotheses:

- `H1`: Trahtman's stable partial order theorem (every strongly connected aperiodic
  automaton with at least two states admits a nontrivial partial order preserved by
  every letter).
- `H2`: The connected frontier where the stable partial order has at least four
  minimal elements and at least four maximal elements.
- `H3`: The disconnected frontier where no comparability component has a least or
  greatest element, some component has at least three minimal elements, and some
  component has at least three maximal elements.

Inside this reduction, `main` proves unconditionally for all state counts `n` and
all alphabets `k`:
1. Every strongly connected aperiodic automaton with a connected stable partial order
   having at most three minimal or at most three maximal elements resets in at most
   `n - 1` steps (via projection onto minima and the single-cycle reachability lemma).
2. By strong induction on `n` via the comparability-component quotient, every
   disconnected stable partial order having a component with a least or greatest
   element, or in which every component has at most two minimal (or at most two
   maximal) elements, resets in at most `n - 1` steps.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R1

/-- Trahtman's stable partial order theorem: every strongly connected aperiodic
automaton with at least two states admits a nontrivial stable partial order. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k),
    2 ≤ n → OMA.S_sync_aperiodic_strong_n_1.Strong δ →
    OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ →
    ∃ r : Fin n → Fin n → Prop,
      (∀ x, r x x) ∧
      (∀ x y, r x y → r y x → x = y) ∧
      (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y a, r x y → r (δ x a) (δ y a)) ∧
      (∃ x y, x ≠ y ∧ r x y)

/-- Connected frontier: strongly connected aperiodic automata admitting a connected
stable partial order with at least four minimal and at least four maximal states
reset in at most n - 1 steps. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k) (r : Fin n → Fin n → Prop),
    1 ≤ n → OMA.S_sync_aperiodic_strong_n_1.Strong δ →
    OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ →
    (∀ x, r x x) → (∀ x y, r x y → r y x → x = y) →
    (∀ x y z, r x y → r y z → r x z) → (∀ x y a, r x y → r (δ x a) (δ y a)) →
    (∀ x y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) →
    (∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧
      (∀ z, r z c → z = c) ∧ (∀ z, r z d → z = d)) →
    (∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ z, r a z → z = a) ∧ (∀ z, r b z → z = b) ∧
      (∀ z, r c z → z = c) ∧ (∀ z, r d z → z = d)) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ OMA.S_sync_aperiodic_strong_n_1.Reset δ w

/-- Disconnected frontier: strongly connected aperiodic automata admitting a
disconnected stable partial order with no least or greatest element in any
component, some component having at least three minimal states, and some component
having at least three maximal states, reset in at most n - 1 steps. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k) (r : Fin n → Fin n → Prop),
    1 ≤ n → OMA.S_sync_aperiodic_strong_n_1.Strong δ →
    OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ →
    (∀ x, r x x) → (∀ x y, r x y → r y x → x = y) →
    (∀ x y z, r x y → r y z → r x z) → (∀ x y a, r x y → r (δ x a) (δ y a)) →
    (∃ x y, ¬ Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) →
    (∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r x y) →
    (∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r y x) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a c ∧
      (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧ (∀ z, r z c → z = c)) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a c ∧
      (∀ z, r a z → z = a) ∧ (∀ z, r b z → z = b) ∧ (∀ z, r c z → z = c)) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ OMA.S_sync_aperiodic_strong_n_1.Reset δ w

theorem act_append {n k : ℕ} (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k)
    (u v : List (Fin k)) (q : Fin n) :
    OMA.S_sync_aperiodic_strong_n_1.act δ (u ++ v) q =
      OMA.S_sync_aperiodic_strong_n_1.act δ v
        (OMA.S_sync_aperiodic_strong_n_1.act δ u q) := by
  simp [OMA.S_sync_aperiodic_strong_n_1.act]

theorem act_replicate {n k : ℕ} (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k)
    (m : ℕ) (a : Fin k) (q : Fin n) :
    OMA.S_sync_aperiodic_strong_n_1.act δ (List.replicate m a) q =
      (fun x => δ x a)^[m] q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, OMA.S_sync_aperiodic_strong_n_1.act, List.foldl_cons,
      Function.iterate_succ_apply]
    exact ih (δ q a)

theorem act_mono {n k : ℕ} {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k}
    {r : Fin n → Fin n → Prop} (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (w : List (Fin k)) :
    ∀ {x y : Fin n}, r x y →
      r (OMA.S_sync_aperiodic_strong_n_1.act δ w x)
        (OMA.S_sync_aperiodic_strong_n_1.act δ w y) := by
  induction w with
  | nil => intro x y h; exact h
  | cons a w ih =>
    intro x y h
    exact ih (hstab x y a h)

theorem iterate_mono {α : Type} {r : α → α → Prop} {f : α → α}
    (hf : ∀ x y, r x y → r (f x) (f y)) (m : ℕ) :
    ∀ {x y : α}, r x y → r (f^[m] x) (f^[m] y) := by
  induction m with
  | zero => intro x y h; exact h
  | succ m ih =>
    intro x y h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf _ _ (ih h)

theorem iterate_stable_add {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (j : ℕ) : f^[s + j] = f^[s] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : f^[s + (j + 1)] = f^[s + 1 + j] := by
      rw [show s + (j + 1) = s + 1 + j by omega]
    rw [h1, Function.iterate_add, ← hs, ← Function.iterate_add]
    exact ih

theorem iterate_stable_ge {α : Type} {f : α → α} {s t : ℕ}
    (hs : f^[s] = f^[s + 1]) (ht : s ≤ t) : f^[t] = f^[s] := by
  rw [show t = s + (t - s) by omega]
  exact iterate_stable_add hs (t - s)

theorem iterate_fixed {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (x : α) : f (f^[s] x) = f^[s] x := by
  have h := congrFun hs x
  rw [Function.iterate_succ_apply'] at h
  exact h.symm

theorem iterate_absorb {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (x : α) : f^[s] (f x) = f^[s] x := by
  have h := congrFun hs x
  rw [Function.iterate_succ_apply] at h
  exact h.symm

theorem iterate_fixed_all {α : Type} {f : α → α} {x : α}
    (hx : f x = x) (m : ℕ) : f^[m] x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, hx]

theorem aperiodic_no_cycle {α : Type} {f : α → α} {s i j : ℕ} {x : α}
    (hs : f^[s] = f^[s + 1]) (hij : i < j) (heq : f^[i] x = f^[j] x) :
    f^[i] x = f^[s] x := by
  let d : ℕ := j - i
  have hd : 0 < d := by omega
  have hper : ∀ t : ℕ, f^[i + t * d] x = f^[i] x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : i + (t + 1) * d = d + (i + t * d) := by
        calc i + (t + 1) * d = i + (t * d + d) := by rw [Nat.add_mul, Nat.one_mul]
          _ = d + (i + t * d) := by omega
      rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply]
      rw [show d + i = j by omega]
      exact heq.symm
  have hge : s ≤ i + s * d := by
    have : s ≤ s * d := Nat.le_mul_of_pos_right s hd
    omega
  rw [← hper s]
  exact congrFun (iterate_stable_ge hs hge) x

theorem orbit_hit_in_subset {n : ℕ} {f : Fin n → Fin n} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) {D : Finset (Fin n)} {r0 x : Fin n}
    (hr0 : r0 ∈ D) (hclosed : ∀ u ∈ D, f u ∈ D) (hx : x ∈ D) (hhit : f^[s] x = r0) :
    f^[D.card - 1] x = r0 := by
  classical
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨r0, hr0⟩
  have hfr0 : f r0 = r0 := by
    rw [← hhit]
    exact iterate_fixed hs x
  have hinD : ∀ t : ℕ, f^[t] x ∈ D := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ ih
  by_contra hne
  have hne_all : ∀ i : Fin D.card, f^[i.1] x ≠ r0 := by
    intro i hi
    apply hne
    have hle : i.1 ≤ D.card - 1 := by omega
    rw [show D.card - 1 = (D.card - 1 - i.1) + i.1 by omega, Function.iterate_add_apply, hi]
    exact iterate_fixed_all hfr0 _
  let g : Fin D.card → {u : Fin n // u ∈ D.erase r0} := fun i =>
    ⟨f^[i.1] x, Finset.mem_erase.mpr ⟨hne_all i, hinD i.1⟩⟩
  have hlt : Fintype.card {u : Fin n // u ∈ D.erase r0} < Fintype.card (Fin D.card) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hr0, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hval : f^[i.1] x = f^[j.1] x := congrArg Subtype.val hge
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hltij | hgtij
  · exact hne_all i ((aperiodic_no_cycle hs hltij hval).trans hhit)
  · exact hne_all j ((aperiodic_no_cycle hs hgtij hval.symm).trans hhit)

theorem exists_minimal_le {n : ℕ} {r : Fin n → Fin n → Prop}
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z) (x : Fin n) :
    ∃ m : Fin n, r m x ∧ ∀ z, r z m → z = m := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun y => r y x)
  have hne : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrefl x⟩⟩
  obtain ⟨m, hmS, hmMin⟩ :=
    Finset.exists_min_image S (fun y => (Finset.univ.filter (fun z => r z y)).card) hne
  have hmx : r m x := (Finset.mem_filter.mp hmS).2
  refine ⟨m, hmx, ?_⟩
  intro z hzm
  by_contra hne_zm
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, htrans z m x hzm hmx⟩
  have hsub : Finset.univ.filter (fun w => r w z) ⊂ Finset.univ.filter (fun w => r w m) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hrefl m⟩, ?_⟩
      intro hm
      have hmz : r m z := (Finset.mem_filter.mp hm).2
      exact hne_zm (hanti z m hzm hmz)
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, htrans w z m (Finset.mem_filter.mp hw).2 hzm⟩
  have hlt := Finset.card_lt_card hsub
  have hle := hmMin z hzS
  omega

theorem exists_maximal_ge {n : ℕ} {r : Fin n → Fin n → Prop}
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z) (x : Fin n) :
    ∃ m : Fin n, r x m ∧ ∀ z, r m z → z = m :=
  exists_minimal_le (r := fun a b => r b a) hrefl (fun a b h1 h2 => hanti a b h2 h1)
    (fun a b c h1 h2 => htrans c b a h2 h1) x

theorem shortest_path_to_set {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k}
    (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (x : Fin n) (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∃ v : List (Fin k),
      OMA.S_sync_aperiodic_strong_n_1.act δ v x ∈ T ∧
      (∀ u : List (Fin k), OMA.S_sync_aperiodic_strong_n_1.act δ u x ∈ T →
        v.length ≤ u.length) ∧
      (∀ i : ℕ, i < v.length →
        OMA.S_sync_aperiodic_strong_n_1.act δ (v.take i) x ∉ T) ∧
      (∀ i j : ℕ, i < v.length → j < v.length →
        OMA.S_sync_aperiodic_strong_n_1.act δ (v.take i) x =
          OMA.S_sync_aperiodic_strong_n_1.act δ (v.take j) x → i = j) := by
  classical
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨w0, hw0⟩ := hstrong x t0
  have hex : ∃ l : ℕ, ∃ u : List (Fin k), u.length = l ∧
      OMA.S_sync_aperiodic_strong_n_1.act δ u x ∈ T :=
    ⟨w0.length, w0, rfl, hw0.symm ▸ ht0⟩
  let L : ℕ := Nat.find hex
  obtain ⟨v, hvlen, hvT⟩ := Nat.find_spec hex
  have hmin : ∀ u : List (Fin k), OMA.S_sync_aperiodic_strong_n_1.act δ u x ∈ T →
      v.length ≤ u.length := by
    intro u hu
    rw [hvlen]
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  refine ⟨v, hvT, hmin, ?_, ?_⟩
  · intro i hi hmem
    have hle := hmin (v.take i) hmem
    rw [List.length_take] at hle
    omega
  · intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · let v' := v.take i ++ v.drop j
      have hv'T : OMA.S_sync_aperiodic_strong_n_1.act δ v' x ∈ T := by
        rw [act_append, heq, ← act_append, List.take_append_drop]
        exact hvT
      have hle := hmin v' hv'T
      have hlen : v'.length = i + (v.length - j) := by
        simp [v', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hi)]
      omega
    · let v' := v.take j ++ v.drop i
      have hv'T : OMA.S_sync_aperiodic_strong_n_1.act δ v' x ∈ T := by
        rw [act_append, ← heq, ← act_append, List.take_append_drop]
        exact hvT
      have hle := hmin v' hv'T
      have hlen : v'.length = j + (v.length - i) := by
        simp [v', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hj)]
      omega

theorem shortest_path_len_le {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k}
    (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (x : Fin n) (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∃ v : List (Fin k), v.length ≤ n - T.card ∧
      OMA.S_sync_aperiodic_strong_n_1.act δ v x ∈ T := by
  classical
  obtain ⟨v, hvT, _, hnotT, hinj⟩ := shortest_path_to_set hstrong x T hT
  refine ⟨v, ?_, hvT⟩
  let g : Fin v.length → {q : Fin n // q ∈ Finset.univ \ T} := fun i =>
    ⟨OMA.S_sync_aperiodic_strong_n_1.act δ (v.take i.1) x,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT i.1 i.2⟩⟩
  have hginj : Function.Injective g := by
    intro i j hij
    exact Fin.ext (hinj i.1 j.1 i.2 j.2 (congrArg Subtype.val hij))
  have hcard := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

theorem connected_synchronizing {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k} {r : Fin n → Fin n → Prop}
    (hn : 1 ≤ n) (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) :
    ∃ w : List (Fin k), OMA.S_sync_aperiodic_strong_n_1.Reset δ w := by
  classical
  let q0 : Fin n := ⟨0, hn⟩
  obtain ⟨z0, _, hz0max⟩ := exists_maximal_ge hrefl hanti htrans q0
  have hbuild : ∀ S : Finset (Fin n), ∃ w : List (Fin k),
      ∀ x ∈ S, ∀ q : Fin n, r x q →
        OMA.S_sync_aperiodic_strong_n_1.act δ w q =
          OMA.S_sync_aperiodic_strong_n_1.act δ w x := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨[], fun x hx => False.elim (Finset.notMem_empty x hx)⟩
    | @insert a S ha ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨u, hu⟩ := hstrong (OMA.S_sync_aperiodic_strong_n_1.act δ w a) z0
      refine ⟨w ++ u, ?_⟩
      intro x hx q hxq
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rw [act_append, act_append, hu]
        have hle : r z0 (OMA.S_sync_aperiodic_strong_n_1.act δ u
            (OMA.S_sync_aperiodic_strong_n_1.act δ w q)) := by
          rw [← hu, ← act_append, ← act_append]
          exact act_mono hstab (w ++ u) hxq
        exact hz0max _ hle
      · rw [act_append, act_append, hw x hxS q hxq]
  obtain ⟨w, hw⟩ := hbuild Finset.univ
  have hcomp : ∀ x y : Fin n, (r x y ∨ r y x) →
      OMA.S_sync_aperiodic_strong_n_1.act δ w x =
        OMA.S_sync_aperiodic_strong_n_1.act δ w y := by
    intro x y hxy
    rcases hxy with h | h
    · exact (hw x (Finset.mem_univ x) y h).symm
    · exact hw y (Finset.mem_univ y) x h
  have hall : ∀ x y : Fin n,
      OMA.S_sync_aperiodic_strong_n_1.act δ w x =
        OMA.S_sync_aperiodic_strong_n_1.act δ w y := by
    intro x y
    induction hconn x y with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hcomp _ _ hstep)
  exact ⟨w, OMA.S_sync_aperiodic_strong_n_1.act δ w q0, fun p => hall p q0⟩

theorem singleton_projection_reset {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k} {r : Fin n → Fin n → Prop}
    (hn : 1 ≤ n) (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (Max : Finset (Fin n)) (hMax : ∀ z, z ∈ Max ↔ ∀ u, r z u → u = z)
    (w : List (Fin k)) (y : Fin n)
    (hwlen : w.length ≤ Max.card - 1)
    (hbelow : ∀ q : Fin n, r y (OMA.S_sync_aperiodic_strong_n_1.act δ w q)) :
    ∃ u : List (Fin k), u.length ≤ n - 1 ∧
      OMA.S_sync_aperiodic_strong_n_1.Reset δ u := by
  have hMaxNe : Max.Nonempty := by
    obtain ⟨z, _, hz⟩ := exists_maximal_ge hrefl hanti htrans ⟨0, hn⟩
    exact ⟨z, (hMax z).mpr hz⟩
  have hMaxPos : 1 ≤ Max.card := Finset.card_pos.mpr hMaxNe
  obtain ⟨v, hvlen, hvMax⟩ := shortest_path_len_le hstrong y Max hMaxNe
  have hMaxLe : Max.card ≤ n := by
    calc Max.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Max
      _ = n := Fintype.card_fin n
  refine ⟨w ++ v, ?_, OMA.S_sync_aperiodic_strong_n_1.act δ v y, ?_⟩
  · rw [List.length_append]
    omega
  · intro q
    rw [act_append]
    exact (hMax _).mp hvMax _ (act_mono hstab v (hbelow q))

theorem reaching_one_cycle {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k} {r : Fin n → Fin n → Prop}
    (hn : 1 ≤ n) (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (haper : OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ)
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (Min Max : Finset (Fin n))
    (hMax : ∀ z, z ∈ Max ↔ ∀ u, r z u → u = z)
    (proj : Fin k → Fin n → Fin n)
    (hproj_le : ∀ a x, x ∈ Min → r (proj a x) (δ x a))
    (w : List (Fin k)) (a : Fin k) (C : Finset (Fin n))
    (hCsub : C ⊆ Min)
    (hCstep : ∀ x ∈ C, proj a x ∈ C)
    (hCcyc : ∀ x ∈ C, ∀ y ∈ C, ∃ t : ℕ, 1 ≤ t ∧ (proj a)^[t] x = y)
    (hwlen : w.length ≤ Max.card - 1)
    (hwC : ∀ q : Fin n, ∃ x ∈ C, r x (OMA.S_sync_aperiodic_strong_n_1.act δ w q)) :
    ∃ u : List (Fin k), u.length ≤ n - 1 ∧
      OMA.S_sync_aperiodic_strong_n_1.Reset δ u := by
  classical
  let f : Fin n → Fin n := fun q => δ q a
  have hf_eq : f = OMA.S_sync_aperiodic_strong_n_1.act δ [a] := rfl
  obtain ⟨s, hs⟩ := haper [a]
  rw [← hf_eq] at hs
  have hf_mono : ∀ x y, r x y → r (f x) (f y) := fun x y h => hstab x y a h
  have he_mono : ∀ x y, r x y → r (f^[s] x) (f^[s] y) := fun _ _ h => iterate_mono hf_mono s h
  have hCne : C.Nonempty := by
    obtain ⟨x, hxC, _⟩ := hwC ⟨0, hn⟩
    exact ⟨x, hxC⟩
  obtain ⟨x0, hx0C⟩ := hCne
  let r0 : Fin n := f^[s] x0
  have he_step : ∀ x ∈ C, r (f^[s] (proj a x)) (f^[s] x) := by
    intro x hxC
    have h1 := he_mono _ _ (hproj_le a x (hCsub hxC))
    rwa [iterate_absorb hs x] at h1
  have he_iter : ∀ t : ℕ, ∀ x ∈ C,
      (proj a)^[t] x ∈ C ∧ r (f^[s] ((proj a)^[t] x)) (f^[s] x) := by
    intro t
    induction t with
    | zero => intro x hxC; exact ⟨hxC, hrefl _⟩
    | succ t ih =>
      intro x hxC
      obtain ⟨hmem, hle⟩ := ih x hxC
      rw [Function.iterate_succ_apply']
      exact ⟨hCstep _ hmem, htrans _ _ _ (he_step _ hmem) hle⟩
  have he_const : ∀ x ∈ C, f^[s] x = r0 := by
    intro x hxC
    obtain ⟨t1, _, ht1⟩ := hCcyc x0 hx0C x hxC
    obtain ⟨t2, _, ht2⟩ := hCcyc x hxC x0 hx0C
    have h1 : r (f^[s] x) (f^[s] x0) := by
      rw [← ht1]
      exact (he_iter t1 x0 hx0C).2
    have h2 : r (f^[s] x0) (f^[s] x) := by
      rw [← ht2]
      exact (he_iter t2 x hxC).2
    exact hanti _ _ h1 h2
  have hproj_iter : ∀ t : ℕ, ∀ x ∈ C, r ((proj a)^[t] x) (f^[t] x) := by
    intro t
    induction t with
    | zero => intro x _; exact hrefl x
    | succ t ih =>
      intro x hxC
      have hmem : (proj a)^[t] x ∈ C := (he_iter t x hxC).1
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact htrans _ _ _ (hproj_le a _ (hCsub hmem)) (hf_mono _ _ (ih x hxC))
  have hCle : ∀ x ∈ C, r x r0 := by
    intro x hxC
    obtain ⟨L, hLpos, hLcyc⟩ := hCcyc x hxC x hxC
    have hpow : ∀ m : ℕ, (proj a)^[m * L] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Function.iterate_add_apply, ih, hLcyc]
    have hge : s ≤ (s + 1) * L := by
      have : s + 1 ≤ (s + 1) * L := Nat.le_mul_of_pos_right (s + 1) hLpos
      omega
    have h1 := hproj_iter ((s + 1) * L) x hxC
    rw [hpow (s + 1), congrFun (iterate_stable_ge hs hge) x, he_const x hxC] at h1
    exact h1
  let D : Finset (Fin n) := Finset.univ.filter (fun u => r u r0)
  have hr0D : r0 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ r0, hrefl r0⟩
  have hfr0 : f r0 = r0 := iterate_fixed hs x0
  have hDclosed : ∀ u ∈ D, f u ∈ D := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hfr0]
    exact hf_mono u r0 (Finset.mem_filter.mp hu).2
  have hDhit : ∀ x ∈ C, f^[D.card - 1] x = r0 := by
    intro x hxC
    exact orbit_hit_in_subset hs hr0D hDclosed
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hCle x hxC⟩) (he_const x hxC)
  have hMaxNe : Max.Nonempty := by
    obtain ⟨z, _, hz⟩ := exists_maximal_ge hrefl hanti htrans ⟨0, hn⟩
    exact ⟨z, (hMax z).mpr hz⟩
  have hMaxPos : 1 ≤ Max.card := Finset.card_pos.mpr hMaxNe
  have hMaxLe : Max.card ≤ n := by
    calc Max.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Max
      _ = n := Fintype.card_fin n
  by_cases hr0Max : r0 ∈ Max
  · have hDsub : D.erase r0 ⊆ Finset.univ \ Max := by
      intro u hu
      obtain ⟨hneq, huD⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩
      intro huMax
      exact hneq ((hMax u).mp huMax r0 (Finset.mem_filter.mp huD).2).symm
    have hDle : D.card - 1 ≤ n - Max.card := by
      have h1 := Finset.card_le_card hDsub
      rw [Finset.card_erase_of_mem hr0D, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    refine ⟨w ++ List.replicate (D.card - 1) a, ?_, r0, ?_⟩
    · rw [List.length_append, List.length_replicate]
      omega
    · intro q
      rw [act_append, act_replicate]
      obtain ⟨x, hxC, hxq⟩ := hwC q
      have hle := iterate_mono hf_mono (D.card - 1) hxq
      rw [hDhit x hxC] at hle
      exact (hMax r0).mp hr0Max _ hle
  · obtain ⟨v, hvMax, hvmin, hnotMax, hinj⟩ := shortest_path_to_set hstrong r0 Max hMaxNe
    have hvpos : 1 ≤ v.length := by
      by_contra h0
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hv0
      exact hr0Max hvMax
    have hnotD : ∀ i : ℕ, 0 < i → i < v.length →
        OMA.S_sync_aperiodic_strong_n_1.act δ (v.take i) r0 ∉ D := by
      intro i hipos hilt hmemD
      have hle : r (OMA.S_sync_aperiodic_strong_n_1.act δ (v.take i) r0) r0 :=
        (Finset.mem_filter.mp hmemD).2
      have hle2 := act_mono hstab (v.drop i) hle
      rw [← act_append, List.take_append_drop] at hle2
      have heq : OMA.S_sync_aperiodic_strong_n_1.act δ (v.drop i) r0 =
          OMA.S_sync_aperiodic_strong_n_1.act δ v r0 :=
        (hMax _).mp hvMax _ hle2
      have hminle := hvmin (v.drop i) (heq.symm ▸ hvMax)
      rw [List.length_drop] at hminle
      omega
    have hdisj : Disjoint D Max := by
      rw [Finset.disjoint_left]
      intro u huD huMax
      have huEq : u = r0 := ((hMax u).mp huMax r0 (Finset.mem_filter.mp huD).2).symm
      exact hr0Max (huEq ▸ huMax)
    let g : Fin (v.length - 1) → {u : Fin n // u ∈ Finset.univ \ (D ∪ Max)} := fun i =>
      ⟨OMA.S_sync_aperiodic_strong_n_1.act δ (v.take (i.1 + 1)) r0, by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with hD | hM
        · exact hnotD (i.1 + 1) (by omega) (by omega) hD
        · exact hnotMax (i.1 + 1) (by omega) hM⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have h1 := hinj (i.1 + 1) (j.1 + 1) (by omega) (by omega) (congrArg Subtype.val hij)
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at hcard
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨r0, hr0D⟩
    have hDMle : D.card + Max.card ≤ n := by
      calc D.card + Max.card = (D ∪ Max).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    refine ⟨w ++ List.replicate (D.card - 1) a ++ v, ?_,
      OMA.S_sync_aperiodic_strong_n_1.act δ v r0, ?_⟩
    · rw [List.length_append, List.length_append, List.length_replicate]
      omega
    · intro q
      rw [act_append, act_append, act_replicate]
      obtain ⟨x, hxC, hxq⟩ := hwC q
      have hle := iterate_mono hf_mono (D.card - 1) hxq
      rw [hDhit x hxC] at hle
      exact (hMax _).mp hvMax _ (act_mono hstab v hle)

theorem connected_min_le_three {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k} {r : Fin n → Fin n → Prop}
    (hn : 1 ≤ n) (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (haper : OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ)
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y)
    (Min Max : Finset (Fin n))
    (hMin : ∀ z, z ∈ Min ↔ ∀ u, r u z → u = z)
    (hMax : ∀ z, z ∈ Max ↔ ∀ u, r z u → u = z)
    (hm3 : Min.card ≤ 3) (hmM : Min.card ≤ Max.card) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      OMA.S_sync_aperiodic_strong_n_1.Reset δ w := by
  classical
  have hMinNe : Min.Nonempty := by
    obtain ⟨m, _, hm⟩ := exists_minimal_le hrefl hanti htrans ⟨0, hn⟩
    exact ⟨m, (hMin m).mpr hm⟩
  have hMinPos : 1 ≤ Min.card := Finset.card_pos.mpr hMinNe
  let proj : Fin k → Fin n → Fin n := fun a x =>
    Classical.choose (exists_minimal_le hrefl hanti htrans (δ x a))
  have hproj_spec : ∀ a x, r (proj a x) (δ x a) ∧ ∀ z, r z (proj a x) → z = proj a x :=
    fun a x => Classical.choose_spec (exists_minimal_le hrefl hanti htrans (δ x a))
  have hproj_mem : ∀ a x, proj a x ∈ Min :=
    fun a x => (hMin _).mpr (hproj_spec a x).2
  have hproj_le : ∀ a x, r (proj a x) (δ x a) :=
    fun a x => (hproj_spec a x).1
  have hproj_word : ∀ w : List (Fin k), ∀ x : Fin n,
      r (w.foldl (fun q a => proj a q) x) (OMA.S_sync_aperiodic_strong_n_1.act δ w x) := by
    intro w
    induction w with
    | nil => intro x; exact hrefl x
    | cons a w ih =>
      intro x
      simp only [List.foldl_cons, OMA.S_sync_aperiodic_strong_n_1.act]
      exact htrans _ _ _ (ih (proj a x)) (act_mono hstab w (hproj_le a x))
  have hproj_strong : ∀ x ∈ Min, ∀ y ∈ Min,
      ∃ w : List (Fin k), w.foldl (fun q a => proj a q) x = y := by
    intro x _ y hy
    obtain ⟨w, hw⟩ := hstrong x y
    refine ⟨w, ?_⟩
    have hle := hproj_word w x
    rw [hw] at hle
    exact (hMin y).mp hy _ hle
  have hproj_sync : ∃ w : List (Fin k), ∃ y ∈ Min,
      ∀ x ∈ Min, w.foldl (fun q a => proj a q) x = y := by
    obtain ⟨w0, q0, hq0⟩ := connected_synchronizing hn hstrong hrefl hanti htrans hstab hconn
    obtain ⟨y0, hy0⟩ := hMinNe
    obtain ⟨u, hu⟩ := hstrong q0 y0
    refine ⟨w0 ++ u, y0, hy0, ?_⟩
    intro x _
    have hle := hproj_word (w0 ++ u) x
    rw [act_append, hq0 x, hu] at hle
    exact (hMin y0).mp hy0 _ hle
  have hproj_not_all_inj : 1 < Min.card →
      ∃ a : Fin k, ∃ x ∈ Min, ∃ y ∈ Min, x ≠ y ∧ proj a x = proj a y := by
    intro hgt1
    by_contra hall
    push Not at hall
    have hinj_word : ∀ w : List (Fin k), ∀ x ∈ Min, ∀ y ∈ Min,
        w.foldl (fun q a => proj a q) x = w.foldl (fun q a => proj a q) y → x = y := by
      intro w
      induction w with
      | nil => intro x _ y _ h; exact h
      | cons a w ih =>
        intro x hx y hy h
        simp only [List.foldl_cons] at h
        have hstep := ih (proj a x) (hproj_mem a x) (proj a y) (hproj_mem a y) h
        by_contra hne
        exact hall a x hx y hy hne hstep
    obtain ⟨ws, ys, _, hws⟩ := hproj_sync
    obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp hgt1
    exact hne (hinj_word ws x1 hx1 x2 hx2 ((hws x1 hx1).trans (hws x2 hx2).symm))
  by_cases hm1 : Min.card = 1
  · obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp hm1
    refine singleton_projection_reset hn hstrong hrefl hanti htrans hstab Max hMax [] y0
      (by simp) ?_
    intro q
    obtain ⟨x, hxq, hxmin⟩ := exists_minimal_le hrefl hanti htrans q
    have hxMem : x ∈ Min := (hMin x).mpr hxmin
    rw [hy0] at hxMem
    rw [Finset.mem_singleton.mp hxMem] at hxq
    exact hxq
  · by_cases hm2 : Min.card = 2
    · obtain ⟨a, x1, hx1, x2, hx2, hne, heq⟩ := hproj_not_all_inj (by omega)
      have hMinEq : Min = {x1, x2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact hx1
          · rw [Finset.mem_singleton.mp hz2]; exact hx2
        · rw [Finset.card_pair hne, hm2]
      refine singleton_projection_reset hn hstrong hrefl hanti htrans hstab Max hMax [a]
        (proj a x1) (by simp; omega) ?_
      intro q
      obtain ⟨x, hxq, hxmin⟩ := exists_minimal_le hrefl hanti htrans q
      have hxMem : x ∈ Min := (hMin x).mpr hxmin
      rw [hMinEq] at hxMem
      have hpa : proj a x = proj a x1 := by
        rcases Finset.mem_insert.mp hxMem with rfl | hx2'
        · rfl
        · rw [Finset.mem_singleton.mp hx2']; exact heq.symm
      rw [← hpa]
      exact htrans _ _ _ (hproj_le a x) (hstab x q a hxq)
    · have hmEq3 : Min.card = 3 := by omega
      have hM3 : 3 ≤ Max.card := by omega
      obtain ⟨x0, x1, x2, h01, h02, h12, hMinEq⟩ := Finset.card_eq_three.mp hmEq3
      have hMinCases : ∀ x ∈ Min, x = x0 ∨ x = x1 ∨ x = x2 := by
        intro x hx
        rw [hMinEq] at hx
        simpa [Finset.mem_insert, Finset.mem_singleton] using hx
      have hBelowWord : ∀ (w : List (Fin k)) (S : Finset (Fin n)),
          (∀ x ∈ Min, w.foldl (fun q a => proj a q) x ∈ S) →
          ∀ q : Fin n, ∃ y ∈ S, r y (OMA.S_sync_aperiodic_strong_n_1.act δ w q) := by
        intro w S hS q
        obtain ⟨x, hxq, hxmin⟩ := exists_minimal_le hrefl hanti htrans q
        have hxMin : x ∈ Min := (hMin x).mpr hxmin
        exact ⟨w.foldl (fun q a => proj a q) x, hS x hxMin,
          htrans _ _ _ (hproj_word w x) (act_mono hstab w hxq)⟩
      have hSingReset : ∀ (w : List (Fin k)) (y : Fin n), w.length ≤ 2 →
          (∀ x ∈ Min, w.foldl (fun q a => proj a q) x = y) →
          ∃ u : List (Fin k), u.length ≤ n - 1 ∧
            OMA.S_sync_aperiodic_strong_n_1.Reset δ u := by
        intro w y hwlen hw
        refine singleton_projection_reset hn hstrong hrefl hanti htrans hstab Max hMax w y
          (by omega) ?_
        intro q
        obtain ⟨x, hxq, hxmin⟩ := exists_minimal_le hrefl hanti htrans q
        have hxMin : x ∈ Min := (hMin x).mpr hxmin
        rw [← hw x hxMin]
        exact htrans _ _ _ (hproj_word w x) (act_mono hstab w hxq)
      have hPairCycle : ∀ (w : List (Fin k)) (b : Fin k) (u v : Fin n),
          w.length ≤ 2 → u ∈ Min → v ∈ Min → proj b u = v → proj b v = u →
          (∀ x ∈ Min, w.foldl (fun q a => proj a q) x = u ∨
            w.foldl (fun q a => proj a q) x = v) →
          ∃ res : List (Fin k), res.length ≤ n - 1 ∧
            OMA.S_sync_aperiodic_strong_n_1.Reset δ res := by
        intro w b u v hwlen huMin hvMin hbu hbv hwUV
        let C : Finset (Fin n) := {u, v}
        have hCsub : C ⊆ Min := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact huMin
          · rw [Finset.mem_singleton.mp hz']; exact hvMin
        have hCstep : ∀ z ∈ C, proj b z ∈ C := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · rw [hbu]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          · rw [Finset.mem_singleton.mp hz', hbv]; exact Finset.mem_insert_self u {v}
        have hCcyc : ∀ x ∈ C, ∀ y ∈ C, ∃ t : ℕ, 1 ≤ t ∧ (proj b)^[t] x = y := by
          intro x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact ⟨2, by omega, by simp [Function.iterate_succ_apply, hbu, hbv]⟩
            · rw [Finset.mem_singleton.mp hy']; exact ⟨1, by omega, by simp [hbu]⟩
          · rw [Finset.mem_singleton.mp hx']
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact ⟨1, by omega, by simp [hbv]⟩
            · rw [Finset.mem_singleton.mp hy']
              exact ⟨2, by omega, by simp [Function.iterate_succ_apply, hbu, hbv]⟩
        refine reaching_one_cycle hn hstrong haper hrefl hanti htrans hstab Min Max hMax
          proj (fun a x _ => hproj_le a x) w b C hCsub hCstep hCcyc (by omega) ?_
        refine hBelowWord w C ?_
        intro x hx
        rcases hwUV x hx with h | h
        · rw [h]; exact Finset.mem_insert_self u {v}
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hTripleCycle : ∀ (b : Fin k) (u v z : Fin n),
          Min = {u, v, z} → proj b u = v → proj b v = z → proj b z = u →
          ∃ res : List (Fin k), res.length ≤ n - 1 ∧
            OMA.S_sync_aperiodic_strong_n_1.Reset δ res := by
        intro b u v z hEq hbu hbv hbz
        have hCcyc : ∀ x ∈ Min, ∀ y ∈ Min, ∃ t : ℕ, 1 ≤ t ∧ (proj b)^[t] x = y := by
          intro x hx y hy
          rw [hEq] at hx hy
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · rcases Finset.mem_insert.mp hy with rfl | hy1
            · exact ⟨3, by omega, by simp [Function.iterate_succ_apply, hbu, hbv, hbz]⟩
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · exact ⟨1, by omega, by simp [hbu]⟩
              · rw [Finset.mem_singleton.mp hy2]
                exact ⟨2, by omega, by simp [Function.iterate_succ_apply, hbu, hbv]⟩
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · rcases Finset.mem_insert.mp hy with rfl | hy1
              · exact ⟨2, by omega, by simp [Function.iterate_succ_apply, hbv, hbz]⟩
              · rcases Finset.mem_insert.mp hy1 with rfl | hy2
                · exact ⟨3, by omega, by simp [Function.iterate_succ_apply, hbu, hbv, hbz]⟩
                · rw [Finset.mem_singleton.mp hy2]; exact ⟨1, by omega, by simp [hbv]⟩
            · rw [Finset.mem_singleton.mp hx2]
              rcases Finset.mem_insert.mp hy with rfl | hy1
              · exact ⟨1, by omega, by simp [hbz]⟩
              · rcases Finset.mem_insert.mp hy1 with rfl | hy2
                · exact ⟨2, by omega, by simp [Function.iterate_succ_apply, hbz, hbu]⟩
                · rw [Finset.mem_singleton.mp hy2]
                  exact ⟨3, by omega, by simp [Function.iterate_succ_apply, hbu, hbv, hbz]⟩
        refine reaching_one_cycle hn hstrong haper hrefl hanti htrans hstab Min Max hMax
          proj (fun a x _ => hproj_le a x) [] b Min (Finset.Subset.refl Min)
          (fun x _ => hproj_mem b x) hCcyc (by simp) ?_
        refine hBelowWord [] Min (fun x hx => hx)
      -- Classify every letter: if any letter is constant, a 3-cycle, or non-idempotent
      -- rank 2, we finish immediately in at most 2 steps.
      by_cases hgood : ∃ a : Fin k,
          (∃ y : Fin n, ∀ x ∈ Min, proj a x = y) ∨
          (∃ u v z : Fin n, Min = {u, v, z} ∧ proj a u = v ∧ proj a v = z ∧ proj a z = u) ∨
          (∃ u v z : Fin n, Min = {u, v, z} ∧ proj a u = v ∧ proj a v = z ∧ proj a z = v) ∨
          (∃ u v z : Fin n, Min = {u, v, z} ∧ proj a u = v ∧ proj a v = z ∧ proj a z = z)
      · rcases hgood with ⟨a, hconst | h3c | h2c | hsq⟩
        · rcases hconst with ⟨y, hy⟩
          exact hSingReset [a] y (by simp) (fun x hx => by simp [hy x hx])
        · rcases h3c with ⟨u, v, z, hEq, h1, h2, h3⟩
          exact hTripleCycle a u v z hEq h1 h2 h3
        · rcases h2c with ⟨u, v, z, hEq, h1, h2, h3⟩
          have hvMin : v ∈ Min := by rw [hEq]; simp
          have hzMin : z ∈ Min := by rw [hEq]; simp
          refine hPairCycle [a] a v z (by simp) hvMin hzMin h2 h3 ?_
          intro x hx
          rw [hEq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · left; simp [h1]
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · right; simp [h2]
            · left; rw [Finset.mem_singleton.mp hx2]; simp [h3]
        · rcases hsq with ⟨u, v, z, hEq, h1, h2, h3⟩
          refine hSingReset [a, a] z (by simp) ?_
          intro x hx
          rw [hEq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · simp [h1, h2]
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · simp [h2, h3]
            · rw [Finset.mem_singleton.mp hx2]; simp [h3]
      · -- Now every letter is either id, a transposition, or an idempotent arrow u -> v.
        have hclass : ∀ a : Fin k,
            (∀ x ∈ Min, proj a x = x) ∨
            (∃ u v z : Fin n, Min = {u, v, z} ∧ u ≠ v ∧ u ≠ z ∧ v ≠ z ∧
              proj a u = v ∧ proj a v = u ∧ proj a z = z) ∨
            (∃ u v z : Fin n, Min = {u, v, z} ∧ u ≠ v ∧ u ≠ z ∧ v ≠ z ∧
              proj a u = v ∧ proj a v = v ∧ proj a z = z) := by
          intro a
          have hp0 := hMinCases (proj a x0) (hproj_mem a x0)
          have hp1 := hMinCases (proj a x1) (hproj_mem a x1)
          have hp2 := hMinCases (proj a x2) (hproj_mem a x2)
          have hPerm012 : Min = {x0, x1, x2} := hMinEq
          have hPerm021 : Min = {x0, x2, x1} := by
            rw [hMinEq]; ext w; simp [or_comm]
          have hPerm102 : Min = {x1, x0, x2} := by
            rw [hMinEq]; ext w; simp [or_left_comm]
          have hPerm120 : Min = {x1, x2, x0} := by
            rw [hMinEq]; ext w; simp [or_comm, or_left_comm]
          have hPerm201 : Min = {x2, x0, x1} := by
            rw [hMinEq]; ext w; simp [or_comm, or_left_comm]
          have hPerm210 : Min = {x2, x1, x0} := by
            rw [hMinEq]; ext w; simp [or_comm, or_left_comm]
          rcases hp0 with h0 | h0 | h0 <;> rcases hp1 with h1 | h1 | h1 <;>
            rcases hp2 with h2 | h2 | h2
          · exfalso; apply hgood; refine ⟨a, Or.inl ⟨x0, ?_⟩⟩
            intro x hx; rcases hMinCases x hx with rfl | rfl | rfl <;> assumption
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inr ⟨x2, x1, x0, hPerm210, h2, h1, h0⟩))⟩
          · right; right; exact ⟨x1, x0, x2, hPerm102, h01.symm, h12, h02, h1, h0, h2⟩
          · right; right; exact ⟨x2, x0, x1, hPerm201, h02.symm, h12.symm, h01, h2, h0, h1⟩
          · right; right; exact ⟨x2, x1, x0, hPerm210, h12.symm, h02.symm, h01.symm, h2, h1, h0⟩
          · left; intro x hx; rcases hMinCases x hx with rfl | rfl | rfl <;> assumption
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inr ⟨x1, x2, x0, hPerm120, h1, h2, h0⟩))⟩
          · right; left; exact ⟨x1, x2, x0, hPerm120, h12, h01.symm, h02.symm, h1, h2, h0⟩
          · right; right; exact ⟨x1, x2, x0, hPerm120, h12, h01.symm, h02.symm, h1, h2, h0⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inl ⟨x2, x0, x1, hPerm201, h2, h0, h1⟩))⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inl ⟨x2, x1, x0, hPerm210, h2, h1, h0⟩))⟩
          · right; left; exact ⟨x0, x1, x2, hPerm012, h01, h02, h12, h0, h1, h2⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inr ⟨x2, x0, x1, hPerm201, h2, h0, h1⟩))⟩
          · exfalso; apply hgood; refine ⟨a, Or.inl ⟨x1, ?_⟩⟩
            intro x hx; rcases hMinCases x hx with rfl | rfl | rfl <;> assumption
          · right; right; exact ⟨x0, x1, x2, hPerm012, h01, h02, h12, h0, h1, h2⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inl ⟨x0, x1, x2, hPerm012, h0, h1, h2⟩)⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inl ⟨x0, x1, x2, hPerm012, h0, h1, h2⟩))⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inr ⟨x0, x1, x2, hPerm012, h0, h1, h2⟩))⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inl ⟨x1, x0, x2, hPerm102, h1, h0, h2⟩))⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inl ⟨x0, x2, x1, hPerm021, h0, h2, h1⟩)⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inr ⟨x1, x0, x2, hPerm102, h1, h0, h2⟩))⟩
          · right; left; exact ⟨x0, x2, x1, hPerm021, h02, h01, h12.symm, h0, h2, h1⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inr ⟨x0, x2, x1, hPerm021, h0, h2, h1⟩))⟩
          · right; right; exact ⟨x0, x2, x1, hPerm021, h02, h01, h12.symm, h0, h2, h1⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inl ⟨x1, x2, x0, hPerm120, h1, h2, h0⟩))⟩
          · exfalso; apply hgood; exact ⟨a, Or.inr (Or.inr (Or.inl ⟨x0, x2, x1, hPerm021, h0, h2, h1⟩))⟩
          · exfalso; apply hgood; refine ⟨a, Or.inl ⟨x2, ?_⟩⟩
            intro x hx; rcases hMinCases x hx with rfl | rfl | rfl <;> assumption
        -- Since proj is not all injective, at least one arrow exists.
        obtain ⟨a1, p1, hp1, p2, hp2, hpne, hpeq⟩ := hproj_not_all_inj (by omega)
        have harrow1 : ∃ u v z : Fin n, Min = {u, v, z} ∧ u ≠ v ∧ u ≠ z ∧ v ≠ z ∧
            proj a1 u = v ∧ proj a1 v = v ∧ proj a1 z = z := by
          rcases hclass a1 with hid | htr | har
          · exfalso; exact hpne (by rw [← hid p1 hp1, ← hid p2 hp2, hpeq])
          · rcases htr with ⟨u, v, z, hEq, huv, huz, hvz, hbu, hbv, hbz⟩
            exfalso
            rw [hEq] at hp1 hp2
            rcases Finset.mem_insert.mp hp1 with rfl | hp1' <;>
              rcases Finset.mem_insert.mp hp2 with rfl | hp2'
            · exact hpne rfl
            · rcases Finset.mem_insert.mp hp2' with rfl | hp2''
              · rw [hbu, hbv] at hpeq; exact huv hpeq.symm
              · rw [Finset.mem_singleton.mp hp2'', hbu, hbz] at hpeq; exact hvz hpeq
            · rcases Finset.mem_insert.mp hp1' with rfl | hp1''
              · rw [hbv, hbu] at hpeq; exact huv hpeq
              · rw [Finset.mem_singleton.mp hp1'', hbz, hbu] at hpeq; exact hvz hpeq.symm
            · rcases Finset.mem_insert.mp hp1' with rfl | hp1'' <;>
                rcases Finset.mem_insert.mp hp2' with rfl | hp2''
              · exact hpne rfl
              · rw [Finset.mem_singleton.mp hp2'', hbv, hbz] at hpeq; exact huz hpeq
              · rw [Finset.mem_singleton.mp hp1'', hbz, hbv] at hpeq; exact huz hpeq.symm
              · rw [Finset.mem_singleton.mp hp1'', Finset.mem_singleton.mp hp2''] at hpne
                exact hpne rfl
          · exact har
        obtain ⟨u, v, z, hMinUVZ, huv, huz, hvz, ha1u, ha1v, ha1z⟩ := harrow1
        have huMin : u ∈ Min := by rw [hMinUVZ]; simp
        have hvMin : v ∈ Min := by rw [hMinUVZ]; simp
        have hzMin : z ∈ Min := by rw [hMinUVZ]; simp
        have hUVZcases : ∀ x ∈ Min, x = u ∨ x = v ∨ x = z := by
          intro x hx; rw [hMinUVZ] at hx; simpa [Finset.mem_insert, Finset.mem_singleton] using hx
        -- Check whether a second arrow from a source different from u and not opposite exists.
        by_cases hother : ∃ a2 : Fin k,
            (proj a2 z = v ∧ proj a2 v = v ∧ proj a2 u = u) ∨
            (proj a2 v = z ∧ proj a2 z = z ∧ proj a2 u = u) ∨
            (proj a2 z = u ∧ proj a2 u = u ∧ proj a2 v = v)
        · rcases hother with ⟨a2, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
          · refine hSingReset [a1, a2] v (by simp) ?_
            intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl <;>
              simp [ha1u, ha1v, ha1z, h1, h2]
          · refine hSingReset [a1, a2] z (by simp) ?_
            intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl <;>
              simp [ha1u, ha1v, ha1z, h1, h2]
          · refine hSingReset [a2, a1] v (by simp) ?_
            intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl <;>
              simp [ha1u, ha1v, h1, h2, h3]
        · -- No merging second arrow exists. Some letter must move z by strong connectivity.
          have hmoveZ : ∃ b : Fin k, proj b z ≠ z := by
            obtain ⟨wz, hwz⟩ := hproj_strong z hzMin u huMin
            by_contra hfix
            push Not at hfix
            have hstay : ∀ w : List (Fin k), w.foldl (fun q a => proj a q) z = z := by
              intro w
              induction w with
              | nil => rfl
              | cons b w ih => simp [List.foldl_cons, hfix b, ih]
            rw [hstay wz] at hwz
            exact huz hwz.symm
          obtain ⟨bz, hbz⟩ := hmoveZ
          have hbz_tr : (proj bz u = z ∧ proj bz z = u ∧ proj bz v = v) ∨
              (proj bz v = z ∧ proj bz z = v ∧ proj bz u = u) := by
            rcases hclass bz with hid | htr | har
            · exact False.elim (hbz (hid z hzMin))
            · rcases htr with ⟨p, q, w, hEq, hpq, hpw, hqw, hbp, hbq, hbw⟩
              have hmem : ∀ s ∈ Min, s = p ∨ s = q ∨ s = w := by
                intro s hs; rw [hEq] at hs; simpa [Finset.mem_insert, Finset.mem_singleton] using hs
              have hzp : z = p ∨ z = q := by
                rcases hmem z hzMin with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact False.elim (hbz (by rw [h, hbw]))
              have hcases3 : (p = u ∧ q = z ∧ w = v) ∨ (p = z ∧ q = u ∧ w = v) ∨
                  (p = v ∧ q = z ∧ w = u) ∨ (p = z ∧ q = v ∧ w = u) := by
                rcases hzp with rfl | rfl
                · have hqMin : q ∈ Min := by rw [hEq]; simp
                  have hwMin : w ∈ Min := by rw [hEq]; simp
                  rcases hUVZcases q hqMin with rfl | rfl | rfl
                  · rcases hUVZcases w hwMin with rfl | rfl | rfl
                    · exact False.elim (hqw rfl)
                    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
                    · exact False.elim (hpw rfl)
                  · rcases hUVZcases w hwMin with rfl | rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
                    · exact False.elim (hqw rfl)
                    · exact False.elim (hpw rfl)
                  · exact False.elim (hpq rfl)
                · have hpMin : p ∈ Min := by rw [hEq]; simp
                  have hwMin : w ∈ Min := by rw [hEq]; simp
                  rcases hUVZcases p hpMin with rfl | rfl | rfl
                  · rcases hUVZcases w hwMin with rfl | rfl | rfl
                    · exact False.elim (hpw rfl)
                    · exact Or.inl ⟨rfl, rfl, rfl⟩
                    · exact False.elim (hqw rfl)
                  · rcases hUVZcases w hwMin with rfl | rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                    · exact False.elim (hpw rfl)
                    · exact False.elim (hqw rfl)
                  · exact False.elim (hpq rfl)
              rcases hcases3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact Or.inl ⟨hbp, hbq, hbw⟩
              · exact Or.inl ⟨hbq, hbp, hbw⟩
              · exact Or.inr ⟨hbp, hbq, hbw⟩
              · exact Or.inr ⟨hbq, hbp, hbw⟩
            · rcases har with ⟨p, q, w, hEq, hpq, hpw, hqw, hbp, hbq, hbw⟩
              have hzp : z = p := by
                have hmem : z ∈ ({p, q, w} : Finset (Fin n)) := hEq ▸ hzMin
                rcases Finset.mem_insert.mp hmem with h | h1
                · exact h
                · rcases Finset.mem_insert.mp h1 with h | h2
                  · exact False.elim (hbz (by rw [h, hbq]))
                  · exact False.elim (hbz (by rw [Finset.mem_singleton.mp h2, hbw]))
              subst hzp
              have hqMin : q ∈ Min := by rw [hEq]; simp
              have hwMin : w ∈ Min := by rw [hEq]; simp
              exfalso
              rcases hUVZcases q hqMin with hq | hq | hq
              · rcases hUVZcases w hwMin with hw | hw | hw
                · exact hqw (hq.trans hw.symm)
                · simp only [hq, hw] at hbp hbq hbw
                  exact hother ⟨bz, Or.inr (Or.inr ⟨hbp, hbq, hbw⟩)⟩
                · exact hpw hw.symm
              · rcases hUVZcases w hwMin with hw | hw | hw
                · simp only [hq, hw] at hbp hbq hbw
                  exact hother ⟨bz, Or.inl ⟨hbp, hbq, hbw⟩⟩
                · exact hqw (hq.trans hw.symm)
                · exact hpw hw.symm
              · exact hpq hq.symm
          rcases hbz_tr with ⟨hbzu, hbzz, hbzv⟩ | ⟨hbzv, hbzz, hbzu⟩
          · -- Transposition (u z) exists. Now check what moves v.
            have hmoveV : ∃ b : Fin k, proj b v ≠ v := by
              obtain ⟨wv, hwv⟩ := hproj_strong v hvMin u huMin
              by_contra hfix
              push Not at hfix
              have hstay : ∀ w : List (Fin k), w.foldl (fun q a => proj a q) v = v := by
                intro w
                induction w with
                | nil => rfl
                | cons b w ih => simp [List.foldl_cons, hfix b, ih]
              rw [hstay wv] at hwv
              exact huv hwv.symm
            obtain ⟨bv, hbv⟩ := hmoveV
            -- Either bv is (v -> u), (u v), or (v z).
            rcases hclass bv with hid | htr | har
            · exact False.elim (hbv (hid v hvMin))
            · rcases htr with ⟨p, q, w, hEq, hpq, hpw, hqw, hbp, hbq, hbw⟩
              have hmem : ∀ s ∈ Min, s = p ∨ s = q ∨ s = w := by
                intro s hs; rw [hEq] at hs; simpa [Finset.mem_insert, Finset.mem_singleton] using hs
              have hvp : v = p ∨ v = q := by
                rcases hmem v hvMin with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact False.elim (hbv (by rw [h, hbw]))
              have hcasesV : (p = u ∧ q = v ∧ w = z) ∨ (p = v ∧ q = u ∧ w = z) ∨
                  (p = v ∧ q = z ∧ w = u) ∨ (p = z ∧ q = v ∧ w = u) := by
                rcases hvp with hvp1 | hvp2
                · have hqMin : q ∈ Min := by rw [hEq]; simp
                  have hwMin : w ∈ Min := by rw [hEq]; simp
                  rcases hUVZcases q hqMin with hq | hq | hq
                  · rcases hUVZcases w hwMin with hw | hw | hw
                    · exact False.elim (hqw (hq.trans hw.symm))
                    · exact False.elim (hpw (hvp1.symm.trans hw.symm))
                    · exact Or.inr (Or.inl ⟨hvp1.symm, hq, hw⟩)
                  · exact False.elim (hpq (hvp1.symm.trans hq.symm))
                  · rcases hUVZcases w hwMin with hw | hw | hw
                    · exact Or.inr (Or.inr (Or.inl ⟨hvp1.symm, hq, hw⟩))
                    · exact False.elim (hpw (hvp1.symm.trans hw.symm))
                    · exact False.elim (hqw (hq.trans hw.symm))
                · have hpMin : p ∈ Min := by rw [hEq]; simp
                  have hwMin : w ∈ Min := by rw [hEq]; simp
                  rcases hUVZcases p hpMin with hp | hp | hp
                  · rcases hUVZcases w hwMin with hw | hw | hw
                    · exact False.elim (hpw (hp.trans hw.symm))
                    · exact False.elim (hqw (hvp2.symm.trans hw.symm))
                    · exact Or.inl ⟨hp, hvp2.symm, hw⟩
                  · exact False.elim (hpq (hp.trans hvp2))
                  · rcases hUVZcases w hwMin with hw | hw | hw
                    · exact Or.inr (Or.inr (Or.inr ⟨hp, hvp2.symm, hw⟩))
                    · exact False.elim (hqw (hvp2.symm.trans hw.symm))
                    · exact False.elim (hpw (hp.trans hw.symm))
              rcases hcasesV with ⟨hp, hq, hw⟩ | ⟨hp, hq, hw⟩ | ⟨hp, hq, hw⟩ | ⟨hp, hq, hw⟩
              · simp only [hp, hq, hw] at hbp hbq hbw
                refine hPairCycle [a1, bv] bz u z (by simp) huMin hzMin hbzu hbzz ?_
                intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl
                · left; simp [ha1u, hbq]
                · left; simp [ha1v, hbq]
                · right; simp [ha1z, hbw]
              · simp only [hp, hq, hw] at hbp hbq hbw
                refine hPairCycle [a1, bv] bz u z (by simp) huMin hzMin hbzu hbzz ?_
                intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl
                · left; simp [ha1u, hbp]
                · left; simp [ha1v, hbp]
                · right; simp [ha1z, hbw]
              · simp only [hp, hq, hw] at hbp hbq hbw
                refine hPairCycle [a1] bv v z (by simp) hvMin hzMin hbp hbq ?_
                intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl
                · left; simp [ha1u]
                · left; simp [ha1v]
                · right; simp [ha1z]
              · simp only [hp, hq, hw] at hbp hbq hbw
                refine hPairCycle [a1] bv v z (by simp) hvMin hzMin hbq hbp ?_
                intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl
                · left; simp [ha1u]
                · left; simp [ha1v]
                · right; simp [ha1z]
            · rcases har with ⟨p, q, w, hEq, hpq, hpw, hqw, hbp, hbq, hbw⟩
              have hvp : p = v := by
                have hmem : v ∈ ({p, q, w} : Finset (Fin n)) := hEq ▸ hvMin
                rcases Finset.mem_insert.mp hmem with h | h1
                · exact h.symm
                · rcases Finset.mem_insert.mp h1 with h | h2
                  · exact False.elim (hbv (by rw [h, hbq]))
                  · exact False.elim (hbv (by rw [Finset.mem_singleton.mp h2, hbw]))
              have hqMin : q ∈ Min := by rw [hEq]; simp
              have hwMin : w ∈ Min := by rw [hEq]; simp
              rcases hUVZcases q hqMin with hq | hq | hq
              · rcases hUVZcases w hwMin with hw | hw | hw
                · exact False.elim (hqw (hq.trans hw.symm))
                · exact False.elim (hpw (hvp.trans hw.symm))
                · simp only [hvp, hq, hw] at hbp hbq hbw
                  refine hPairCycle [bv] bz u z (by simp) huMin hzMin hbzu hbzz ?_
                  intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl
                  · left; simp [hbq]
                  · left; simp [hbp]
                  · right; simp [hbw]
              · exact False.elim (hpq (hvp.trans hq.symm))
              · rcases hUVZcases w hwMin with hw | hw | hw
                · simp only [hvp, hq, hw] at hbp hbq hbw
                  exact False.elim (hother ⟨bv, Or.inr (Or.inl ⟨hbp, hbq, hbw⟩)⟩)
                · exact False.elim (hpw (hvp.trans hw.symm))
                · exact False.elim (hqw (hq.trans hw.symm))
          · -- Transposition (v z) exists: [a1] lands in {v, z}, the 2-cycle of bz!
            refine hPairCycle [a1] bz v z (by simp) hvMin hzMin hbzv hbzz ?_
            intro x hx; rcases hUVZcases x hx with rfl | rfl | rfl
            · left; simp [ha1u]
            · left; simp [ha1v]
            · right; simp [ha1z]

theorem connected_min_or_max_le_three {n k : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k} {r : Fin n → Fin n → Prop}
    (hn : 1 ≤ n) (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (haper : OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ)
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y)
    (Min Max : Finset (Fin n))
    (hMin : ∀ z, z ∈ Min ↔ ∀ u, r u z → u = z)
    (hMax : ∀ z, z ∈ Max ↔ ∀ u, r z u → u = z)
    (h3 : Min.card ≤ 3 ∨ Max.card ≤ 3) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      OMA.S_sync_aperiodic_strong_n_1.Reset δ w := by
  by_cases hle : Min.card ≤ Max.card
  · exact connected_min_le_three hn hstrong haper hrefl hanti htrans hstab hconn
      Min Max hMin hMax (by omega) hle
  · have hconnOp : ∀ x y, Relation.ReflTransGen (fun u v => r v u ∨ r u v) x y := by
      intro x y
      induction hconn x y with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (Or.symm hstep)
    exact connected_min_le_three (r := fun a b => r b a) hn hstrong haper hrefl
      (fun a b h1 h2 => hanti a b h2 h1) (fun a b c h1 h2 => htrans c b a h2 h1)
      (fun a b c h => hstab b a c h) hconnOp Max Min hMax hMin (by omega) (by omega)

theorem comp_symm {n : ℕ} {r : Fin n → Fin n → Prop} {x y : Fin n}
    (h : Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) :
    Relation.ReflTransGen (fun u v => r u v ∨ r v u) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

theorem comp_stab {n k : ℕ} {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k}
    {r : Fin n → Fin n → Prop} (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    {x y : Fin n} (a : Fin k)
    (h : Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) :
    Relation.ReflTransGen (fun u v => r u v ∨ r v u) (δ x a) (δ y a) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hstep with h1 | h1
    · exact Or.inl (hstab _ _ a h1)
    · exact Or.inr (hstab _ _ a h1)

theorem disconnected_all_two_min {n k c : ℕ}
    {δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k}
    {δQ : OMA.S_sync_aperiodic_strong_n_1.Aut c k}
    {r : Fin n → Fin n → Prop} {π : Fin n → Fin c}
    (hn : 1 ≤ n) (hstrong : OMA.S_sync_aperiodic_strong_n_1.Strong δ)
    (hstrongQ : OMA.S_sync_aperiodic_strong_n_1.Strong δQ)
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hstab : ∀ x y a, r x y → r (δ x a) (δ y a))
    (hπ_iff : ∀ x y, π x = π y ↔ Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y)
    (hπ_surj : Function.Surjective π)
    (hπ_act : ∀ w x, π (OMA.S_sync_aperiodic_strong_n_1.act δ w x) =
      OMA.S_sync_aperiodic_strong_n_1.act δQ w (π x))
    (wQ : List (Fin k)) (i0 : Fin c)
    (hwQlen : wQ.length ≤ c - 1)
    (hwQ : ∀ x : Fin n, π (OMA.S_sync_aperiodic_strong_n_1.act δ wQ x) = i0)
    (hnoLeast : ∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r x y)
    (hnoGreatest : ∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r y x)
    (hAtMostTwoMin : ¬ ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a d ∧
      (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧ (∀ z, r z d → z = d)) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      OMA.S_sync_aperiodic_strong_n_1.Reset δ w := by
  classical
  let Max : Finset (Fin n) := Finset.univ.filter (fun z => ∀ u, r z u → u = z)
  have hMax : ∀ z, z ∈ Max ↔ ∀ u, r z u → u = z := fun z => by simp [Max]
  -- Every component has at least 2 maximal elements, so Max.card >= 2 * c.
  have hFiberMax2 : ∀ i : Fin c, 2 ≤ (Max.filter (fun z => π z = i)).card := by
    intro i
    obtain ⟨x, hx⟩ := hπ_surj i
    obtain ⟨m1, hxm1, hm1max⟩ := exists_maximal_ge hrefl hanti htrans x
    have hπm1 : π m1 = i := by
      rw [← hx]; exact (hπ_iff m1 x).mpr (comp_symm (Relation.ReflTransGen.single (Or.inl hxm1)))
    obtain ⟨y, hm1y, hnotle⟩ := hnoGreatest m1
    obtain ⟨m2, hym2, hm2max⟩ := exists_maximal_ge hrefl hanti htrans y
    have hπm2 : π m2 = i := by
      rw [← hπm1]
      exact (hπ_iff m2 m1).mpr (comp_symm (hm1y.trans (Relation.ReflTransGen.single (Or.inl hym2))))
    have hne : m1 ≠ m2 := by
      intro heq
      subst heq
      exact hnotle hym2
    have hsub : ({m1, m2} : Finset (Fin n)) ⊆ Max.filter (fun z => π z = i) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz1 | hz2
      · rw [hz1]; exact Finset.mem_filter.mpr ⟨(hMax m1).mpr hm1max, hπm1⟩
      · rw [Finset.mem_singleton.mp hz2]
        exact Finset.mem_filter.mpr ⟨(hMax m2).mpr hm2max, hπm2⟩
    calc 2 = ({m1, m2} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ (Max.filter (fun z => π z = i)).card := Finset.card_le_card hsub
  have hMaxGe2c : 2 * c ≤ Max.card := by
    have hpart : Max = Finset.univ.biUnion (fun i : Fin c => Max.filter (fun z => π z = i)) := by
      ext z
      simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c))
        (fun i => Max.filter (fun z => π z = i)) := by
      intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hzi hzj
      exact hij ((Finset.mem_filter.mp hzi).2.symm.trans (Finset.mem_filter.mp hzj).2)
    rw [hpart, Finset.card_biUnion hdisj]
    calc 2 * c = ∑ _i : Fin c, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin c, (Max.filter (fun z => π z = i)).card :=
        Finset.sum_le_sum (fun i _ => hFiberMax2 i)
  -- Every component has exactly 2 minimal elements and a common upper bound.
  have hCompMin2 : ∀ i : Fin c, ∃ a b : Fin n, a ≠ b ∧ π a = i ∧ π b = i ∧
      (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧
      (∀ z, π z = i → (∀ w, r w z → w = z) → z = a ∨ z = b) := by
    intro i
    obtain ⟨x, hx⟩ := hπ_surj i
    obtain ⟨a, hax, hamin⟩ := exists_minimal_le hrefl hanti htrans x
    have hπa : π a = i := by
      rw [← hx]; exact (hπ_iff a x).mpr (Relation.ReflTransGen.single (Or.inl hax))
    obtain ⟨y, hay, hnotle⟩ := hnoLeast a
    obtain ⟨b, hby, hbmin⟩ := exists_minimal_le hrefl hanti htrans y
    have hπb : π b = i := by
      rw [← hπa]
      exact (hπ_iff b a).mpr (comp_symm (hay.trans (Relation.ReflTransGen.single (Or.inr hby))))
    have hab : a ≠ b := by
      intro heq
      subst heq
      exact hnotle hby
    refine ⟨a, b, hab, hπa, hπb, hamin, hbmin, ?_⟩
    intro z hπz hzmin
    by_contra hneither
    push Not at hneither
    apply hAtMostTwoMin
    exact ⟨a, b, z, hab, hneither.1.symm, hneither.2.symm,
      (hπ_iff a b).mp (hπa.trans hπb.symm), (hπ_iff a z).mp (hπa.trans hπz.symm),
      hamin, hbmin, hzmin⟩
  let U : Finset (Fin n) := Finset.univ.filter (fun z =>
    ∀ x : Fin n, π x = π z → (∀ w, r w x → w = x) → r x z)
  have hUne : U.Nonempty := by
    let i : Fin c := π ⟨0, hn⟩
    obtain ⟨a, b, hab, hπa, hπb, hamin, hbmin, htwo⟩ := hCompMin2 i
    by_contra hEmpty
    have hNoCommon : ∀ z : Fin n, π z = i → ¬ (r a z ∧ r b z) := by
      intro z hπz ⟨haz, hbz⟩
      apply hEmpty
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
      intro x hπx hxmin
      rcases htwo x (hπx.trans hπz) hxmin with rfl | rfl
      · exact haz
      · exact hbz
    have hPres : ∀ x y : Fin n, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y →
        π x = i → r a x → r a y := by
      intro x y hpath hπx hax
      induction hpath with
      | refl => exact hax
      | @tail y1 y2 h12 hstep ih =>
        have hπy1 : π y1 = i := ((hπ_iff y1 x).mpr (comp_symm h12)).trans hπx
        have hπy2 : π y2 = i :=
          ((hπ_iff y2 y1).mpr (Relation.ReflTransGen.single hstep.symm)).trans hπy1
        have hay1 : r a y1 := ih
        rcases hstep with hle | hle
        · exact htrans a y1 y2 hay1 hle
        · obtain ⟨m, hmy2, hmmin⟩ := exists_minimal_le hrefl hanti htrans y2
          have hπm : π m = i :=
            ((hπ_iff m y2).mpr (Relation.ReflTransGen.single (Or.inl hmy2))).trans hπy2
          rcases htwo m hπm hmmin with hm | hm
          · rw [hm] at hmy2; exact hmy2
          · rw [hm] at hmy2
            exact False.elim (hNoCommon y1 hπy1 ⟨hay1, htrans b y2 y1 hmy2 hle⟩)
    have hba : r a b := hPres a b ((hπ_iff a b).mp (hπa.trans hπb.symm)) hπa (hrefl a)
    exact hab (hbmin a hba)
  have hUprop : ∃ q : Fin n, q ∉ U := by
    obtain ⟨a, b, hab, hπa, hπb, hamin, hbmin, _⟩ := hCompMin2 (π ⟨0, hn⟩)
    refine ⟨a, ?_⟩
    intro haU
    have hba : r b a := (Finset.mem_filter.mp haU).2 b (hπb.trans hπa.symm) hbmin
    exact hab (hamin b hba).symm
  -- Find an edge leaving U.
  obtain ⟨z0, hz0U⟩ := hUne
  obtain ⟨qOut, hqOut⟩ := hUprop
  obtain ⟨wOut, hwOut⟩ := hstrong z0 qOut
  have hExit : ∃ z ∈ U, ∃ α : Fin k, δ z α ∉ U := by
    have haux : ∀ w : List (Fin k), ∀ z : Fin n, z ∈ U →
        OMA.S_sync_aperiodic_strong_n_1.act δ w z ∉ U →
        ∃ u ∈ U, ∃ α : Fin k, δ u α ∉ U := by
      intro w
      induction w with
      | nil => intro z hz hnot; exact False.elim (hnot hz)
      | cons α w ih =>
        intro z hz hnot
        by_cases hstep : δ z α ∈ U
        · exact ih (δ z α) hstep hnot
        · exact ⟨z, hz, α, hstep⟩
    exact haux wOut z0 hz0U (hwOut.symm ▸ hqOut)
  obtain ⟨z, hzU, α, hzαNotU⟩ := hExit
  let C : Fin c := π z
  let C' : Fin c := π (δ z α)
  obtain ⟨u, huz, humin⟩ := exists_minimal_le hrefl hanti htrans (δ z α)
  have hπu : π u = C' := (hπ_iff u (δ z α)).mpr (Relation.ReflTransGen.single (Or.inl huz))
  obtain ⟨a', b', ha'b', hπa', hπb', ha'min, hb'min, htwo'⟩ := hCompMin2 C'
  have huUnique : ∀ x : Fin n, π x = C' → (∀ w, r w x → w = x) → r x (δ z α) → x = u := by
    intro x hπx hxmin hxz
    have hexNot : ∃ v : Fin n, π v = C' ∧ (∀ w, r w v → w = v) ∧ ¬ r v (δ z α) := by
      by_contra hall
      push Not at hall
      exact hzαNotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨v, hπv, hvmin, hvnot⟩ := hexNot
    rcases htwo' v hπv hvmin with rfl | rfl
    · have hxu : x = b' := by
        rcases htwo' x hπx hxmin with rfl | rfl
        · exact False.elim (hvnot hxz)
        · rfl
      have huEq : u = b' := by
        rcases htwo' u hπu humin with rfl | rfl
        · exact False.elim (hvnot huz)
        · rfl
      exact hxu.trans huEq.symm
    · have hxu : x = a' := by
        rcases htwo' x hπx hxmin with rfl | rfl
        · rfl
        · exact False.elim (hvnot hxz)
      have huEq : u = a' := by
        rcases htwo' u hπu humin with rfl | rfl
        · rfl
        · exact False.elim (hvnot huz)
      exact hxu.trans huEq.symm
  have hAllAboveU : ∀ q : Fin n, π q = C → r u (δ q α) := by
    intro q hπq
    obtain ⟨x, hxq, hxmin⟩ := exists_minimal_le hrefl hanti htrans q
    have hπx : π x = C :=
      ((hπ_iff x q).mpr (Relation.ReflTransGen.single (Or.inl hxq))).trans hπq
    have hxz : r x z := (Finset.mem_filter.mp hzU).2 x hπx hxmin
    have hδxz : r (δ x α) (δ z α) := hstab x z α hxz
    obtain ⟨m, hmδx, hmmin⟩ := exists_minimal_le hrefl hanti htrans (δ x α)
    have hmz : r m (δ z α) := htrans m (δ x α) (δ z α) hmδx hδxz
    have hπm : π m = C' := (hπ_iff m (δ z α)).mpr (Relation.ReflTransGen.single (Or.inl hmz))
    have hmu : m = u := huUnique m hπm hmmin hmz
    rw [← hmu]
    exact htrans m (δ x α) (δ q α) hmδx (hstab x q α hxq)
  -- Build reset word: wQ (<= c-1) ++ w1 (<= c-1) ++ [α] (1) ++ w2 (<= n - 2c).
  obtain ⟨w1, hw1len, hw1⟩ :=
    shortest_path_len_le hstrongQ i0 ({C} : Finset (Fin c)) (Finset.singleton_nonempty C)
  rw [Finset.card_singleton] at hw1len
  have hw1eq : OMA.S_sync_aperiodic_strong_n_1.act δQ w1 i0 = C :=
    Finset.mem_singleton.mp hw1
  have hMaxNe : Max.Nonempty := by
    obtain ⟨m, _, hm⟩ := exists_maximal_ge hrefl hanti htrans ⟨0, hn⟩
    exact ⟨m, (hMax m).mpr hm⟩
  obtain ⟨w2, hw2len, hw2Max⟩ := shortest_path_len_le hstrong u Max hMaxNe
  have hMaxLe : Max.card ≤ n := by
    calc Max.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Max
      _ = n := Fintype.card_fin n
  have hcpos : 1 ≤ c := by
    have : Nonempty (Fin c) := ⟨i0⟩
    exact Fin.pos i0
  refine ⟨wQ ++ w1 ++ [α] ++ w2, ?_, OMA.S_sync_aperiodic_strong_n_1.act δ w2 u, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro q
    rw [act_append, act_append, act_append]
    have hπq1 : π (OMA.S_sync_aperiodic_strong_n_1.act δ w1
        (OMA.S_sync_aperiodic_strong_n_1.act δ wQ q)) = C := by
      rw [hπ_act w1, hwQ q, hw1eq]
    have hle := hAllAboveU _ hπq1
    exact (hMax _).mp hw2Max _ (act_mono hstab w2 hle)

theorem main_strong_ind (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ n : ℕ, ∀ (k : ℕ) (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k),
      1 ≤ n → OMA.S_sync_aperiodic_strong_n_1.Strong δ →
      OMA.S_sync_aperiodic_strong_n_1.Aperiodic δ →
      ∃ w : List (Fin k), w.length ≤ n - 1 ∧
        OMA.S_sync_aperiodic_strong_n_1.Reset δ w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k δ hn hstrong haper
    classical
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨[], by simp, ⟨0, by omega⟩, ?_⟩
      intro p
      exact Fin.ext (by omega)
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨r, hrefl, hanti, htrans, hstab, xne, yne, hxy_ne, hxy_r⟩ :=
        h1 n k δ hn2 hstrong haper
      let Min : Finset (Fin n) := Finset.univ.filter (fun z => ∀ u, r u z → u = z)
      let Max : Finset (Fin n) := Finset.univ.filter (fun z => ∀ u, r z u → u = z)
      have hMin : ∀ z, z ∈ Min ↔ ∀ u, r u z → u = z := fun z => by simp [Min]
      have hMax : ∀ z, z ∈ Max ↔ ∀ u, r z u → u = z := fun z => by simp [Max]
      by_cases hconn : ∀ x y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y
      · by_cases hsmall : Min.card ≤ 3 ∨ Max.card ≤ 3
        · exact connected_min_or_max_le_three hn hstrong haper hrefl hanti htrans hstab hconn
            Min Max hMin hMax hsmall
        · push Not at hsmall
          obtain ⟨hMin4, hMax4⟩ := hsmall
          have hex4 : ∀ S : Finset (Fin n), 4 ≤ S.card →
              ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
                a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S := by
            intro S hS
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
            have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
            have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
              0 < ((S.erase a).erase b).card)
            have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
            have hc1 : c ∈ S.erase a := (Finset.mem_erase.mp hc).2
            have hac : a ≠ c := (Finset.mem_erase.mp hc1).1.symm
            have hcS : c ∈ S := (Finset.mem_erase.mp hc1).2
            obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
                Finset.card_erase_of_mem ha]; omega :
              0 < (((S.erase a).erase b).erase c).card)
            have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
            have hd2 : d ∈ (S.erase a).erase b := (Finset.mem_erase.mp hd).2
            have hbd : b ≠ d := (Finset.mem_erase.mp hd2).1.symm
            have hd1 : d ∈ S.erase a := (Finset.mem_erase.mp hd2).2
            have had : a ≠ d := (Finset.mem_erase.mp hd1).1.symm
            have hdS : d ∈ S := (Finset.mem_erase.mp hd1).2
            exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hbS, hcS, hdS⟩
          obtain ⟨a1, b1, c1, d1, h12, h13, h14, h23, h24, h34, ha1, hb1, hc1, hd1⟩ :=
            hex4 Min (by omega)
          obtain ⟨a2, b2, c2, d2, g12, g13, g14, g23, g24, g34, ha2, hb2, hc2, hd2⟩ :=
            hex4 Max (by omega)
          exact h2 n k δ r hn hstrong haper hrefl hanti htrans hstab hconn
            ⟨a1, b1, c1, d1, h12, h13, h14, h23, h24, h34,
              (hMin a1).mp ha1, (hMin b1).mp hb1, (hMin c1).mp hc1, (hMin d1).mp hd1⟩
            ⟨a2, b2, c2, d2, g12, g13, g14, g23, g24, g34,
              (hMax a2).mp ha2, (hMax b2).mp hb2, (hMax c2).mp hc2, (hMax d2).mp hd2⟩
      · -- Disconnected stable partial order: construct the comparability-component quotient.
        have hdisconn : ∃ x y, ¬ Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y := by
          push Not at hconn
          exact hconn
        let rep : Fin n → Fin n := fun x =>
          (Finset.univ.filter (fun y => Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y)).min'
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩⟩
        have hrep_mem : ∀ x, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x (rep x) :=
          fun x => (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
        have hrep_le : ∀ x y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y → rep x ≤ y :=
          fun x y hxy => Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩)
        have hrep_iff : ∀ x y, rep x = rep y ↔
            Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y := by
          intro x y
          constructor
          · intro heq
            exact (hrep_mem x).trans (heq ▸ comp_symm (hrep_mem y))
          · intro hxy
            have hset : Finset.univ.filter
                (fun z => Relation.ReflTransGen (fun u v => r u v ∨ r v u) x z) =
                Finset.univ.filter
                (fun z => Relation.ReflTransGen (fun u v => r u v ∨ r v u) y z) := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => (comp_symm hxy).trans h, fun h => hxy.trans h⟩
            exact le_antisymm
              (hrep_le x (rep y) (hxy.trans (hrep_mem y)))
              (hrep_le y (rep x) ((comp_symm hxy).trans (hrep_mem x)))
        let Reps : Finset (Fin n) := Finset.univ.image rep
        let c : ℕ := Reps.card
        let e : {x : Fin n // x ∈ Reps} ≃ Fin c :=
          Fintype.equivFinOfCardEq (Fintype.card_coe Reps)
        let π : Fin n → Fin c := fun x =>
          e ⟨rep x, Finset.mem_image_of_mem rep (Finset.mem_univ x)⟩
        have hπ_iff : ∀ x y, π x = π y ↔
            Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y := by
          intro x y
          constructor
          · intro h
            exact (hrep_iff x y).mp (congrArg Subtype.val (e.injective h))
          · intro h
            exact congrArg e (Subtype.ext ((hrep_iff x y).mpr h))
        let sec : Fin c → Fin n := fun i => (e.symm i).1
        have hπ_sec : ∀ i : Fin c, π (sec i) = i := by
          intro i
          have hmem : sec i ∈ Reps := (e.symm i).2
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
          have hrep_eq : rep (sec i) = sec i := by
            rw [← hy]
            exact (hrep_iff (rep y) y).mpr (comp_symm (hrep_mem y))
          have hsub : (⟨rep (sec i), Finset.mem_image_of_mem rep (Finset.mem_univ _)⟩ :
              {x : Fin n // x ∈ Reps}) = e.symm i := Subtype.ext hrep_eq
          change e ⟨rep (sec i), _⟩ = i
          rw [hsub]
          exact e.apply_symm_apply i
        have hπ_surj : Function.Surjective π := fun i => ⟨sec i, hπ_sec i⟩
        let δQ : OMA.S_sync_aperiodic_strong_n_1.Aut c k := fun i a => π (δ (sec i) a)
        have hπ_step : ∀ x a, π (δ x a) = δQ (π x) a := by
          intro x a
          exact (hπ_iff _ _).mpr (comp_stab hstab a ((hπ_iff _ _).mp (hπ_sec (π x)).symm))
        have hπ_act : ∀ w x, π (OMA.S_sync_aperiodic_strong_n_1.act δ w x) =
            OMA.S_sync_aperiodic_strong_n_1.act δQ w (π x) := by
          intro w
          induction w with
          | nil => intro x; rfl
          | cons a w ih =>
            intro x
            change π (OMA.S_sync_aperiodic_strong_n_1.act δ w (δ x a)) =
              OMA.S_sync_aperiodic_strong_n_1.act δQ w (δQ (π x) a)
            rw [ih (δ x a), hπ_step x a]
        have hcpos : 1 ≤ c := Finset.card_pos.mpr
          ⟨rep ⟨0, hn⟩, Finset.mem_image_of_mem rep (Finset.mem_univ _)⟩
        have hclt : c < n := by
          have hcomp_xy : Relation.ReflTransGen (fun u v => r u v ∨ r v u) xne yne :=
            Relation.ReflTransGen.single (Or.inl hxy_r)
          have hnotMem : max xne yne ∉ Reps := by
            intro hmem
            obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem
            have hle1 : rep z ≤ xne := by
              have hzx : Relation.ReflTransGen (fun u v => r u v ∨ r v u) z xne := by
                have hzm := hrep_mem z
                rw [hz] at hzm
                rcases le_total xne yne with hxy | hyx
                · rw [max_eq_right hxy] at hzm
                  exact hzm.trans (comp_symm hcomp_xy)
                · rw [max_eq_left hyx] at hzm
                  exact hzm
              exact hrep_le z xne hzx
            have hle2 : rep z ≤ yne := by
              have hzy : Relation.ReflTransGen (fun u v => r u v ∨ r v u) z yne := by
                have hzm := hrep_mem z
                rw [hz] at hzm
                rcases le_total xne yne with hxy | hyx
                · rw [max_eq_right hxy] at hzm
                  exact hzm
                · rw [max_eq_left hyx] at hzm
                  exact hzm.trans hcomp_xy
              exact hrep_le z yne hzy
            rw [hz] at hle1 hle2
            rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
            · rw [max_eq_right (le_of_lt hlt)] at hle1
              exact not_lt_of_ge hle1 hlt
            · rw [max_eq_left (le_of_lt hgt)] at hle2
              exact not_lt_of_ge hle2 hgt
          have hssub : Reps ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ Reps)]
            exact ⟨max xne yne, Finset.mem_univ _, hnotMem⟩
          calc c = Reps.card := rfl
            _ < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hssub
            _ = n := Fintype.card_fin n
        have hstrongQ : OMA.S_sync_aperiodic_strong_n_1.Strong δQ := by
          intro i j
          obtain ⟨w, hw⟩ := hstrong (sec i) (sec j)
          refine ⟨w, ?_⟩
          rw [← hπ_sec i, ← hπ_act w (sec i), hw, hπ_sec j]
        have haperQ : OMA.S_sync_aperiodic_strong_n_1.Aperiodic δQ := by
          intro w
          obtain ⟨m, hm⟩ := haper w
          refine ⟨m, ?_⟩
          have hiter : ∀ t : ℕ, ∀ x : Fin n,
              π ((OMA.S_sync_aperiodic_strong_n_1.act δ w)^[t] x) =
                (OMA.S_sync_aperiodic_strong_n_1.act δQ w)^[t] (π x) := by
            intro t
            induction t with
            | zero => intro x; rfl
            | succ t ih =>
              intro x
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hπ_act, ih x]
          funext i
          rw [← hπ_sec i, ← hiter m (sec i), ← hiter (m + 1) (sec i), hm]
        obtain ⟨wQ, hwQlen, i0, hwQ⟩ := ih c hclt k δQ hcpos hstrongQ haperQ
        have hwQ' : ∀ x : Fin n, π (OMA.S_sync_aperiodic_strong_n_1.act δ wQ x) = i0 := by
          intro x
          rw [hπ_act wQ x]
          exact hwQ (π x)
        -- Case A: some component has a least or greatest element (a good component).
        by_cases hgoodComp :
            (∃ x : Fin n, ∀ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y → r x y) ∨
            (∃ x : Fin n, ∀ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y → r y x)
        · let Good : Finset (Fin c) := Finset.univ.filter (fun i =>
            (∃ x, π x = i ∧ ∀ y, π y = i → r x y) ∨ (∃ x, π x = i ∧ ∀ y, π y = i → r y x))
          have hGoodNe : Good.Nonempty := by
            rcases hgoodComp with ⟨x, hx⟩ | ⟨x, hx⟩
            · refine ⟨π x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨x, rfl, ?_⟩⟩⟩
              intro y hy
              exact hx y ((hπ_iff x y).mp hy.symm)
            · refine ⟨π x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x, rfl, ?_⟩⟩⟩
              intro y hy
              exact hx y ((hπ_iff x y).mp hy.symm)
          let b : ℕ := c - Good.card
          have hGoodLe : Good.card ≤ c := by
            calc Good.card ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_univ Good
              _ = c := Fintype.card_fin c
          obtain ⟨w1, hw1len, hw1Good⟩ := shortest_path_len_le hstrongQ i0 Good hGoodNe
          let ig : Fin c := OMA.S_sync_aperiodic_strong_n_1.act δQ w1 i0
          -- Count Min and Max across components: >= 1 in good, >= 2 in non-good.
          have hFiberCount : ∀ (S : Finset (Fin n)),
              (∀ i : Fin c, 1 ≤ (S.filter (fun z => π z = i)).card) →
              (∀ i : Fin c, i ∉ Good → 2 ≤ (S.filter (fun z => π z = i)).card) →
              c + b ≤ S.card := by
            intro S hge1 hge2
            have hpart : S = Finset.univ.biUnion (fun i : Fin c => S.filter (fun z => π z = i)) := by
              ext z; simp
            have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c))
                (fun i => S.filter (fun z => π z = i)) := by
              intro i _ j _ hij
              show Disjoint _ _
              rw [Finset.disjoint_left]
              intro z hzi hzj
              exact hij ((Finset.mem_filter.mp hzi).2.symm.trans (Finset.mem_filter.mp hzj).2)
            rw [hpart, Finset.card_biUnion hdisj]
            have hsum : ∑ i : Fin c, (if i ∈ Good then 1 else 2) ≤
                ∑ i : Fin c, (S.filter (fun z => π z = i)).card := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              by_cases hi : i ∈ Good
              · rw [if_pos hi]; exact hge1 i
              · rw [if_neg hi]; exact hge2 i hi
            have hval : ∑ i : Fin c, (if i ∈ Good then 1 else 2) = c + b := by
              have hsplit : ∑ i : Fin c, (if i ∈ Good then 1 else 2) =
                  (∑ i ∈ Good, 1) + (∑ i ∈ Finset.univ \ Good, 2) := by
                have h1 : ∑ i : Fin c, (if i ∈ Good then 1 else 2) =
                    (∑ i ∈ Good, (if i ∈ Good then 1 else 2)) +
                    (∑ i ∈ Finset.univ \ Good, (if i ∈ Good then 1 else 2)) := by
                  rw [← Finset.sum_union Finset.disjoint_sdiff,
                    Finset.union_sdiff_of_subset (Finset.subset_univ Good)]
                rw [h1]
                congr 1
                · exact Finset.sum_congr rfl (fun i hi => if_pos hi)
                · exact Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2)
              have hs1 : ∑ _i ∈ Good, (1 : ℕ) = Good.card := by
                rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
              have hs2 : ∑ _i ∈ Finset.univ \ Good, (2 : ℕ) = (c - Good.card) * 2 := by
                rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_sdiff, Finset.inter_univ,
                  Finset.card_univ, Fintype.card_fin]
              rw [hsplit, hs1, hs2]
              omega
            omega
          have hMinGe : c + b ≤ Min.card := by
            refine hFiberCount Min ?_ ?_
            · intro i
              obtain ⟨x, hx⟩ := hπ_surj i
              obtain ⟨m, hmx, hmmin⟩ := exists_minimal_le hrefl hanti htrans x
              have hπm : π m = i :=
                ((hπ_iff m x).mpr (Relation.ReflTransGen.single (Or.inl hmx))).trans hx
              exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨(hMin m).mpr hmmin, hπm⟩⟩
            · intro i hiNotGood
              obtain ⟨x, hx⟩ := hπ_surj i
              obtain ⟨m1, hm1x, hm1min⟩ := exists_minimal_le hrefl hanti htrans x
              have hπm1 : π m1 = i :=
                ((hπ_iff m1 x).mpr (Relation.ReflTransGen.single (Or.inl hm1x))).trans hx
              have hNotLeast : ∃ y, π y = i ∧ ¬ r m1 y := by
                by_contra hall
                push Not at hall
                exact hiNotGood (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ⟨m1, hπm1, hall⟩⟩)
              obtain ⟨y, hπy, hnotle⟩ := hNotLeast
              obtain ⟨m2, hm2y, hm2min⟩ := exists_minimal_le hrefl hanti htrans y
              have hπm2 : π m2 = i :=
                ((hπ_iff m2 y).mpr (Relation.ReflTransGen.single (Or.inl hm2y))).trans hπy
              have hne : m1 ≠ m2 := by
                intro heq; subst heq; exact hnotle hm2y
              have hsub : ({m1, m2} : Finset (Fin n)) ⊆ Min.filter (fun z => π z = i) := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hz1 | hz2
                · rw [hz1]; exact Finset.mem_filter.mpr ⟨(hMin m1).mpr hm1min, hπm1⟩
                · rw [Finset.mem_singleton.mp hz2]
                  exact Finset.mem_filter.mpr ⟨(hMin m2).mpr hm2min, hπm2⟩
              calc 2 = ({m1, m2} : Finset (Fin n)).card := (Finset.card_pair hne).symm
                _ ≤ (Min.filter (fun z => π z = i)).card := Finset.card_le_card hsub
          have hMaxGe : c + b ≤ Max.card := by
            refine hFiberCount Max ?_ ?_
            · intro i
              obtain ⟨x, hx⟩ := hπ_surj i
              obtain ⟨m, hxm, hmmax⟩ := exists_maximal_ge hrefl hanti htrans x
              have hπm : π m = i :=
                ((hπ_iff m x).mpr (comp_symm (Relation.ReflTransGen.single (Or.inl hxm)))).trans hx
              exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨(hMax m).mpr hmmax, hπm⟩⟩
            · intro i hiNotGood
              obtain ⟨x, hx⟩ := hπ_surj i
              obtain ⟨m1, hxm1, hm1max⟩ := exists_maximal_ge hrefl hanti htrans x
              have hπm1 : π m1 = i :=
                ((hπ_iff m1 x).mpr (comp_symm (Relation.ReflTransGen.single (Or.inl hxm1)))).trans hx
              have hNotGreat : ∃ y, π y = i ∧ ¬ r y m1 := by
                by_contra hall
                push Not at hall
                exact hiNotGood (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr ⟨m1, hπm1, hall⟩⟩)
              obtain ⟨y, hπy, hnotle⟩ := hNotGreat
              obtain ⟨m2, hym2, hm2max⟩ := exists_maximal_ge hrefl hanti htrans y
              have hπm2 : π m2 = i :=
                ((hπ_iff m2 y).mpr (comp_symm (Relation.ReflTransGen.single (Or.inl hym2)))).trans hπy
              have hne : m1 ≠ m2 := by
                intro heq; subst heq; exact hnotle hym2
              have hsub : ({m1, m2} : Finset (Fin n)) ⊆ Max.filter (fun z => π z = i) := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hz1 | hz2
                · rw [hz1]; exact Finset.mem_filter.mpr ⟨(hMax m1).mpr hm1max, hπm1⟩
                · rw [Finset.mem_singleton.mp hz2]
                  exact Finset.mem_filter.mpr ⟨(hMax m2).mpr hm2max, hπm2⟩
              calc 2 = ({m1, m2} : Finset (Fin n)).card := (Finset.card_pair hne).symm
                _ ≤ (Max.filter (fun z => π z = i)).card := Finset.card_le_card hsub
          have hMinLe : Min.card ≤ n := by
            calc Min.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Min
              _ = n := Fintype.card_fin n
          have hMaxLe : Max.card ≤ n := by
            calc Max.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Max
              _ = n := Fintype.card_fin n
          rcases (Finset.mem_filter.mp hw1Good).2 with ⟨xL, _, hxL⟩ | ⟨xG, _, hxG⟩
          · have hMaxNe : Max.Nonempty := by
              obtain ⟨m, _, hm⟩ := exists_maximal_ge hrefl hanti htrans ⟨0, hn⟩
              exact ⟨m, (hMax m).mpr hm⟩
            obtain ⟨w2, hw2len, hw2Max⟩ := shortest_path_len_le hstrong xL Max hMaxNe
            refine ⟨wQ ++ w1 ++ w2, ?_, OMA.S_sync_aperiodic_strong_n_1.act δ w2 xL, ?_⟩
            · simp only [List.length_append]
              omega
            · intro q
              rw [act_append, act_append]
              have hπq : π (OMA.S_sync_aperiodic_strong_n_1.act δ w1
                  (OMA.S_sync_aperiodic_strong_n_1.act δ wQ q)) = ig := by
                rw [hπ_act w1, hwQ' q]
              exact (hMax _).mp hw2Max _ (act_mono hstab w2 (hxL _ hπq))
          · have hMinNe : Min.Nonempty := by
              obtain ⟨m, _, hm⟩ := exists_minimal_le hrefl hanti htrans ⟨0, hn⟩
              exact ⟨m, (hMin m).mpr hm⟩
            obtain ⟨w2, hw2len, hw2Min⟩ := shortest_path_len_le hstrong xG Min hMinNe
            refine ⟨wQ ++ w1 ++ w2, ?_, OMA.S_sync_aperiodic_strong_n_1.act δ w2 xG, ?_⟩
            · simp only [List.length_append]
              omega
            · intro q
              rw [act_append, act_append]
              have hπq : π (OMA.S_sync_aperiodic_strong_n_1.act δ w1
                  (OMA.S_sync_aperiodic_strong_n_1.act δ wQ q)) = ig := by
                rw [hπ_act w1, hwQ' q]
              exact (hMin _).mp hw2Min _ (act_mono hstab w2 (hxG _ hπq))
        · -- Case B: no component has a least or greatest element.
          push Not at hgoodComp
          obtain ⟨hnoLeast, hnoGreatest⟩ := hgoodComp
          by_cases h3min : ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
              Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
              Relation.ReflTransGen (fun u v => r u v ∨ r v u) a d ∧
              (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧ (∀ z, r z d → z = d)
          · by_cases h3max : ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
                Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
                Relation.ReflTransGen (fun u v => r u v ∨ r v u) a d ∧
                (∀ z, r a z → z = a) ∧ (∀ z, r b z → z = b) ∧ (∀ z, r d z → z = d)
            · exact h3 n k δ r hn hstrong haper hrefl hanti htrans hstab hdisconn
                hnoLeast hnoGreatest h3min h3max
            · -- Dual case: every component has at most 2 maximal elements.
              have hcompOp : ∀ u v : Fin n,
                  Relation.ReflTransGen (fun x y => r y x ∨ r x y) u v ↔
                    Relation.ReflTransGen (fun x y => r x y ∨ r y x) u v := by
                intro u v
                constructor
                · intro h
                  induction h with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (Or.symm hs)
                · intro h
                  induction h with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (Or.symm hs)
              exact disconnected_all_two_min (r := fun a b => r b a)
                hn hstrong hstrongQ hrefl (fun a b h1 h2 => hanti a b h2 h1)
                (fun a b d h1 h2 => htrans d b a h2 h1) (fun a b α h => hstab b a α h)
                (fun x y => (hπ_iff x y).trans (hcompOp x y).symm) hπ_surj hπ_act
                wQ i0 hwQlen hwQ'
                (fun x => by
                  obtain ⟨y, hy1, hy2⟩ := hnoGreatest x
                  exact ⟨y, (hcompOp x y).mpr hy1, hy2⟩)
                (fun x => by
                  obtain ⟨y, hy1, hy2⟩ := hnoLeast x
                  exact ⟨y, (hcompOp x y).mpr hy1, hy2⟩)
                (fun hex => h3max (by
                  obtain ⟨a, b, d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hex
                  exact ⟨a, b, d, h1, h2, h3, (hcompOp a b).mp h4, (hcompOp a d).mp h5, h6, h7, h8⟩))
          · exact disconnected_all_two_min hn hstrong hstrongQ hrefl hanti htrans hstab
              hπ_iff hπ_surj hπ_act wQ i0 hwQlen hwQ' hnoLeast hnoGreatest h3min

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sync_aperiodic_strong_n_1.main := by
  intro h1 h2 h3 n k δ hn hstrong haper
  exact main_strong_ind h1 h2 h3 n k δ hn hstrong haper

end OMA.R_sync_aperiodic_strong_n_1_R1
