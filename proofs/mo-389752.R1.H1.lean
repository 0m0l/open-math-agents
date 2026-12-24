import OMAReductions.R_mo_389752_R1
import Mathlib

-- Step mo-389752.R1.H1: hypothesis H1 of reduction mo-389752.R1
-- Credit: @lennyRug
-- H1 := ∃ (n : ℕ) (x : Cell n), 2 < n ∧ edgeCell x ∧ winsOpening x

/-!
On the 3 x 3 board the corner cell `(2, 0)` is a winning opening for Red.
A Boolean game-tree search `chk` over lists mirrors `redWins`; it is proved sound once and
then evaluated by the kernel.
-/

open OMA.S_mo_389752

namespace OMA.Hex3

/-- Boolean adjacency on the 3 x 3 board. -/
def adjB (a b : Cell 3) : Bool :=
  decide ((a.1.val = b.1.val ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
    (a.2.val = b.2.val ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)) ∨
    (a.1.val + 1 = b.1.val ∧ b.2.val + 1 = a.2.val) ∨
    (b.1.val + 1 = a.1.val ∧ a.2.val + 1 = b.2.val))

lemma adjB_sound (a b : Cell 3) (h : adjB a b = true) : adjacent a b := by
  simp only [adjB, decide_eq_true_eq] at h
  simp only [adjacent]
  omega

/-- One round of the reachability closure inside `red`. -/
def stepS (red S : List (Cell 3)) : List (Cell 3) :=
  red.filter (fun b => S.any (fun a => a == b || adjB a b))

/-- Boolean test: `red` joins row `0` to row `2`. -/
def conn (red : List (Cell 3)) : Bool :=
  ((stepS red)^[5] (red.filter (fun x => x.1.val == 0))).any (fun y => y.1.val + 1 == 3)

/-- A cell of `red` reachable inside `red` from the top row. -/
def Good (red : List (Cell 3)) (b : Cell 3) : Prop :=
  b ∈ red ∧ ∃ x ∈ red, x.1.val = 0 ∧
    Relation.ReflTransGen
      (fun a b => a ∈ red.toFinset ∧ b ∈ red.toFinset ∧ adjacent a b) x b

lemma stepS_good (red S : List (Cell 3)) (hS : ∀ b ∈ S, Good red b) :
    ∀ b ∈ stepS red S, Good red b := by
  intro b hb
  simp only [stepS, List.mem_filter, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨hbr, a, haS, h⟩ := hb
  obtain ⟨har, x, hx, hx0, hpath⟩ := hS a haS
  rcases h with rfl | h
  · exact ⟨hbr, x, hx, hx0, hpath⟩
  · exact ⟨hbr, x, hx, hx0,
      hpath.tail ⟨List.mem_toFinset.2 har, List.mem_toFinset.2 hbr, adjB_sound a b h⟩⟩

lemma iter_good (red : List (Cell 3)) (m : ℕ) (S : List (Cell 3)) (hS : ∀ b ∈ S, Good red b) :
    ∀ b ∈ (stepS red)^[m] S, Good red b := by
  induction m generalizing S with
  | zero => simpa using hS
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (stepS_good red S hS)

lemma conn_sound (red : List (Cell 3)) (h : conn red = true) : connected red.toFinset := by
  simp only [conn, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨y, hy, hy2⟩ := h
  have h0 : ∀ b ∈ red.filter (fun x => x.1.val == 0), Good red b := by
    intro b hb
    simp only [List.mem_filter, beq_iff_eq] at hb
    exact ⟨hb.1, b, hb.1, hb.2, Relation.ReflTransGen.refl⟩
  obtain ⟨hyr, x, hx, hx0, hpath⟩ := iter_good red 5 _ h0 y hy
  exact ⟨x, List.mem_toFinset.2 hx, y, List.mem_toFinset.2 hyr, hx0, hy2, hpath⟩

/-- Boolean game-tree search mirroring `redWins`. -/
def chk : ℕ → Bool → List (Cell 3) → List (Cell 3) → Bool
  | 0, _, red, _ => conn red
  | k + 1, true, red, free => free.any (fun x => chk k false (x :: red) (free.erase x))
  | k + 1, false, red, free => free.all (fun x => chk k true red (free.erase x))

lemma toFinset_erase (l : List (Cell 3)) (hl : l.Nodup) (x : Cell 3) :
    (l.erase x).toFinset = l.toFinset.erase x := by
  ext y
  simp [hl.mem_erase_iff, and_comm]

lemma chk_sound : ∀ (k : ℕ) (b : Bool) (red free : List (Cell 3)), free.Nodup →
    chk k b red free = true → redWins k b red.toFinset free.toFinset := by
  intro k
  induction k with
  | zero =>
    intro b red free _ h
    simp only [chk] at h
    simp only [redWins]
    exact conn_sound red h
  | succ k ih =>
    intro b red free hf h
    cases b with
    | true =>
      simp only [chk, List.any_eq_true] at h
      obtain ⟨x, hx, hc⟩ := h
      simp only [redWins]
      refine ⟨x, List.mem_toFinset.2 hx, ?_⟩
      have h1 := ih false (x :: red) (free.erase x) (hf.erase x) hc
      rwa [List.toFinset_cons, toFinset_erase free hf] at h1
    | false =>
      simp only [chk, List.all_eq_true] at h
      simp only [redWins]
      intro x hx
      have h1 := ih true red (free.erase x) (hf.erase x) (h x (List.mem_toFinset.1 hx))
      rwa [toFinset_erase free hf] at h1

lemma certificate :
    chk 8 false [((2 : Fin 3), (0 : Fin 3))]
      [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)] = true := by
  decide +kernel

end OMA.Hex3

theorem OMA.solution : OMA.R_mo_389752_R1.H1 := by
  refine ⟨3, ((2 : Fin 3), (0 : Fin 3)), by norm_num, Or.inr (Or.inl rfl), ?_⟩
  have h := OMA.Hex3.chk_sound 8 false [((2 : Fin 3), (0 : Fin 3))]
    [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)] (by decide)
    OMA.Hex3.certificate
  have e1 : ([((2 : Fin 3), (0 : Fin 3))] : List (Cell 3)).toFinset
      = {((2 : Fin 3), (0 : Fin 3))} := by decide
  have e2 : ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)] :
      List (Cell 3)).toFinset = Finset.univ.erase ((2 : Fin 3), (0 : Fin 3)) := by decide
  rw [e1, e2] at h
  exact h
