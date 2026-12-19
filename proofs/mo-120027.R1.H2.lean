import OMAReductions.R_mo_120027_R1
import Mathlib

-- Step mo-120027.R1.H2: Upper bound: if 2d > n the set reached in m - 1 steps and the in-neighbourhood of a vertex of indegree at least d intersect, closing a walk of length m. Lower bound: the complete bipartite digraph on the sides below and above n / 2 has outdegrees at least n / 2 and every closed walk has even length.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_mo_120027_R1.H2 := by
  show ∀ (n m : ℕ), 0 < n → 3 ≤ m → Odd m → IsGreatest {d : ℕ | OMA.S_mo_120027.FeasibleOutdegree n m d} (n / 2)
  -- key fact: minimum outdegree above n / 2 forces a closed walk of every length m ≥ 2
  have K : ∀ (n m d : ℕ) (adj : Fin n → Fin n → Prop), 0 < n → 2 ≤ m →
      (∀ v, ¬ OMA.S_mo_120027.Walk adj v v m) →
      (∀ v, d ≤ OMA.S_mo_120027.outdegree adj v) → 2 * d ≤ n := by
    intro n m d adj hn hm hnw hout
    classical
    by_contra hlt
    have hd1 : 1 ≤ d := by omega
    have hN : ∀ v, ∃ s : Finset (Fin n), (∀ w, w ∈ s ↔ adj v w) ∧ d ≤ s.card := by
      intro v
      have h := hout v
      unfold OMA.S_mo_120027.outdegree at h
      exact ⟨_, fun w => by simp, h⟩
    choose Nout hNmem hNcard using hN
    -- an edge can be appended at the end of a walk
    have app : ∀ (u w : Fin n) (k : ℕ), OMA.S_mo_120027.Walk adj u w k → ∀ x, adj w x →
        OMA.S_mo_120027.Walk adj u x (k + 1) := by
      intro u w k h
      induction h with
      | nil v =>
        intro x hx
        exact OMA.S_mo_120027.Walk.step hx (OMA.S_mo_120027.Walk.nil x)
      | step hstep _ ih =>
        intro x hx
        exact OMA.S_mo_120027.Walk.step hstep (ih x hx)
    -- the set reached in exactly k ≥ 1 steps has at least d elements
    have hR : ∀ k, 1 ≤ k → ∀ v,
        d ≤ (Finset.univ.filter (fun w => OMA.S_mo_120027.Walk adj v w k)).card := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro v
        refine (hNcard v).trans (Finset.card_le_card ?_)
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          OMA.S_mo_120027.Walk.step ((hNmem v w).mp hw) (OMA.S_mo_120027.Walk.nil w)⟩
      | succ k hk ih =>
        intro v
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le hd1 (hNcard v))
        refine (ih x).trans (Finset.card_le_card ?_)
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          OMA.S_mo_120027.Walk.step ((hNmem v x).mp hx) (Finset.mem_filter.mp hw).2⟩
    -- some vertex has indegree at least d
    have hin : ∃ v, d ≤ (Finset.univ.filter (fun u => adj u v)).card := by
      by_contra hno
      have h1 : ∑ v : Fin n, (Finset.univ.filter (fun u => adj u v)).card
          < ∑ _v : Fin n, d :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun v _ => lt_of_not_ge (fun h => hno ⟨v, h⟩))
      have h2 : ∑ _v : Fin n, d
          ≤ ∑ u : Fin n, (Finset.univ.filter (fun w => adj u w)).card := by
        refine Finset.sum_le_sum (fun u _ => (hNcard u).trans (Finset.card_le_card ?_))
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hNmem u w).mp hw⟩
      have h3 : ∑ v : Fin n, (Finset.univ.filter (fun u => adj u v)).card
          = ∑ u : Fin n, (Finset.univ.filter (fun w => adj u w)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      omega
    obtain ⟨v, hv⟩ := hin
    have hcard : (Finset.univ : Finset (Fin n)).card
        < (Finset.univ.filter (fun w => OMA.S_mo_120027.Walk adj v w (m - 1))).card
          + (Finset.univ.filter (fun u => adj u v)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have := hR (m - 1) (by omega) v
      omega
    obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ _) (Finset.subset_univ _) hcard
    have hw1 := (Finset.mem_filter.mp (Finset.mem_of_mem_inter_left hw)).2
    have hw2 := (Finset.mem_filter.mp (Finset.mem_of_mem_inter_right hw)).2
    have hwalk := app v w (m - 1) hw1 v hw2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hwalk
    exact hnw v hwalk
  intro n m hn hm hodd
  constructor
  · -- the balanced complete bipartite digraph has no odd closed walk
    show OMA.S_mo_120027.FeasibleOutdegree n m (n / 2)
    have B3 : ∀ a b c : Bool, a ≠ b → (a = c ↔ ¬ b = c) := by decide
    obtain ⟨adj, hadj⟩ : ∃ adj : Fin n → Fin n → Prop,
        ∀ u v, adj u v ↔ decide (u.val < n / 2) ≠ decide (v.val < n / 2) :=
      ⟨fun u v => decide (u.val < n / 2) ≠ decide (v.val < n / 2), fun _ _ => Iff.rfl⟩
    have key : ∀ (u w : Fin n) (k : ℕ), OMA.S_mo_120027.Walk adj u w k →
        (decide (u.val < n / 2) = decide (w.val < n / 2) ↔ Even k) := by
      intro u w k h
      induction h with
      | nil v => simp
      | @step u v w k hstep _ ih =>
        rw [Nat.even_add_one, ← ih]
        exact B3 _ _ _ ((hadj u v).mp hstep)
    refine ⟨adj, fun v h => (hadj v v).mp h rfl, ?_, ?_⟩
    · intro v hw
      exact (Nat.not_even_iff_odd.mpr hodd) ((key v v m hw).mp rfl)
    · intro v
      classical
      unfold OMA.S_mo_120027.outdegree
      by_cases hv : v.val < n / 2
      · refine le_trans (le_of_eq (Finset.card_fin (n / 2)).symm)
          (Finset.card_le_card_of_injOn
            (fun i : Fin (n / 2) => (⟨i.val + n / 2, by have := i.isLt; omega⟩ : Fin n)) ?_ ?_)
        · intro i _
          have h2 : ¬ (i.val + n / 2 < n / 2) := by omega
          refine Finset.mem_coe.mpr ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine (hadj _ _).mpr ?_
          simp [hv, h2]
        · intro a _ b _ hab
          have h' : a.val + n / 2 = b.val + n / 2 := congrArg Fin.val hab
          exact Fin.ext (by omega)
      · refine le_trans (le_of_eq (Finset.card_fin (n / 2)).symm)
          (Finset.card_le_card_of_injOn
            (fun i : Fin (n / 2) => (⟨i.val, by have := i.isLt; omega⟩ : Fin n)) ?_ ?_)
        · intro i _
          have h2 : i.val < n / 2 := i.isLt
          refine Finset.mem_coe.mpr ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine (hadj _ _).mpr ?_
          simp [hv, h2]
        · intro a _ b _ hab
          have h' := congrArg (fun x : Fin n => x.val) hab
          exact Fin.ext h'
  · intro d hd
    obtain ⟨adj, -, hnw, hout⟩ := hd
    have h2d := K n m d adj hn (by omega) hnw hout
    omega
