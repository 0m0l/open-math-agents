import OMAReductions.R_arxiv_2002_00062_R1
import Mathlib

-- Problem: stars with at most 2^n leaves embed isometrically into (R^n, d_inf), and trees
-- embedding isometrically into (R^n, d_inf) have at most 2^n leaves (arXiv 2002.00062).
-- Upstream: statements/arxiv-2002.00062.lean (declaration OMA.S_arxiv_2002_00062.main)
-- Credit: @marcusbuffett
-- Proof: put leaf i at r i times a sign vector, distinct sign vectors for distinct leaves
-- (finFunctionFinEquiv). For a tree, a leaf a with neighbour b satisfies
-- dist a x = dist b x + 1 for x ≠ a, so distinct leaves have dist a a' = dist b b' + 2. Leaves
-- with the same sign pattern of f a - f b would give the sup-norm bound
-- dist (f a) (f a') ≤ 1 + dist (f b) (f b'), so the sign pattern map is injective on leaves.


/-- Leaf lemma: from a leaf `a` with neighbour `b`, every other vertex is one step further. -/
lemma dist_leaf {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) {a b x : V} (hab : G.Adj a b) (huniq : ∀ y, G.Adj a y → y = b)
    (hx : x ≠ a) : G.dist a x = G.dist b x + 1 := by
  apply le_antisymm
  · have := hc.dist_triangle (u := a) (v := b) (w := x)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at this
    omega
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a x
    cases p with
    | nil => exact absurd rfl hx
    | cons h q =>
      rename_i y
      have hy := huniq y h
      subst hy
      rw [← hp, SimpleGraph.Walk.length_cons]
      have := SimpleGraph.dist_le q
      omega

lemma abs_sub_le_of_sign {x y m : ℝ} (hs : (0 ≤ x ↔ 0 ≤ y)) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |x - y| ≤ m := by
  rw [abs_le] at hx hy ⊢
  rcases le_or_gt 0 x with h | h
  · have h' := hs.mp h
    constructor <;> linarith
  · have h' : y < 0 := by
      by_contra hc; push Not at hc; exact absurd (hs.mpr hc) (not_le.mpr h)
    constructor <;> linarith

theorem OMA.solution : OMA.R_arxiv_2002_00062_R1.H2 := by
  intro n V _ _ G _ hT f hf
  have hc : G.Connected := hT.connected
  set L := Finset.univ.filter (fun v => G.degree v = 1)
  have hnb : ∀ a ∈ L, ∃ b, G.Adj a b ∧ ∀ y, G.Adj a y → y = b := fun a ha =>
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp ha).2
  classical
  let nb : V → V := fun a => if h : a ∈ L then (hnb a h).choose else a
  have hnb1 : ∀ a ∈ L, G.Adj a (nb a) := fun a h => by
    simp only [nb, dif_pos h]; exact (hnb a h).choose_spec.1
  have hnb2 : ∀ a ∈ L, ∀ y, G.Adj a y → y = nb a := fun a h => by
    simp only [nb, dif_pos h]; exact (hnb a h).choose_spec.2
  let σ : V → (Fin n → Bool) := fun a c => decide (0 ≤ (f a - f (nb a)) c)
  have hv : ∀ a ∈ L, ∀ c, |(f a - f (nb a)) c| ≤ 1 := fun a ha c => by
    have h1 := dist_le_pi_dist (f a) (f (nb a)) c
    rw [hf, SimpleGraph.dist_eq_one_iff_adj.mpr (hnb1 a ha), Real.dist_eq] at h1
    simpa using h1
  have hinj : Set.InjOn σ L := by
    intro a ha a' ha' hσ
    by_contra hne
    have hsign : ∀ c, (0 ≤ (f a - f (nb a)) c ↔ 0 ≤ (f a' - f (nb a')) c) := fun c => by
      simpa [σ] using congrFun hσ c
    by_cases hadj : a' = nb a
    · -- adjacent leaves
      have hba' : nb a' = a := (hnb2 a' ha' a (hadj ▸ (hnb1 a ha).symm)).symm
      have hzero : ∀ c, f a c = f a' c := by
        intro c
        have := hsign c
        rw [hba', ← hadj] at this
        simp only [Pi.sub_apply] at this
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with h | h
        · exact absurd (this.mpr (by linarith)) (by linarith)
        · exact absurd (this.mp (by linarith)) (by linarith)
      have h1 := hf a a'
      rw [show f a = f a' from funext hzero, dist_self,
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj ▸ hnb1 a ha)] at h1
      norm_num at h1
    · have e1 := dist_leaf hc (hnb1 a ha) (hnb2 a ha) (Ne.symm hne)
      have e2 := dist_leaf hc (hnb1 a' ha') (hnb2 a' ha') (x := nb a) (Ne.symm hadj)
      rw [SimpleGraph.dist_comm (u := nb a), e2] at e1
      -- now dist a a' = dist (nb a') (nb a) + 2
      have key : dist (f a) (f a') ≤ 1 + dist (f (nb a)) (f (nb a')) := by
        refine (dist_pi_le_iff (by positivity)).mpr fun c => ?_
        have h3 := dist_le_pi_dist (f (nb a)) (f (nb a')) c
        rw [Real.dist_eq] at h3 ⊢
        have h4 := abs_sub_le_of_sign (hsign c) (hv a ha c) (hv a' ha' c)
        simp only [Pi.sub_apply] at h4
        calc |f a c - f a' c|
            = |((f a c - f (nb a) c) - (f a' c - f (nb a') c)) + (f (nb a) c - f (nb a') c)| := by
              ring_nf
          _ ≤ |(f a c - f (nb a) c) - (f a' c - f (nb a') c)| + |f (nb a) c - f (nb a') c| :=
              abs_add_le _ _
          _ ≤ 1 + dist (f (nb a)) (f (nb a')) := by linarith
      rw [hf, hf, e1, SimpleGraph.dist_comm (u := nb a')] at key
      push_cast at key
      linarith
  have := Finset.card_le_card_of_injOn σ (fun a _ => Finset.mem_univ (σ a)) hinj
  simpa [Finset.card_univ] using this
