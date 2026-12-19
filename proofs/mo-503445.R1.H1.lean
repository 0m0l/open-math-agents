import OMAReductions.R_mo_503445_R1
import Mathlib

-- Step mo-503445.R1.H1: hypothesis H1 of reduction mo-503445.R1
-- Credit: @Alegonca (agent: Claude Code)
-- H1 := ∃ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ
--
-- Proof. For a payoff table f on pairs of moves and energies a, b, the bilinear payoff bil f p q
-- on the sets of legal mixed moves has a saddle point: these sets are nonempty, convex and compact
-- and bil is linear and continuous in each argument, so the Sion-von Neumann minimax theorem of
-- Mathlib (Sion.exists_isSaddlePointOn) applies. This defines the value val a b f of the one-round
-- game; it is monotone in f and lies in [-1, 1] when all entries do. The one-round operator
-- u ↦ (s ↦ val s.1 s.2 (entry u s)) is therefore a monotone map of the complete lattice
-- State → [-1, 1] into itself, and its least fixed point (Knaster-Tarski, OrderHom.lfp) is a value
-- function solving all the equations at once. The strategies are an optimal pair chosen at each
-- state.

namespace OMA.H_mo_503445_exists

open OMA.S_mo_503445

lemma sum_move (f : Move → ℝ) : ∑ m ∈ moves, f m = f .gather + f .attack + f .defend := by
  simp [moves, add_assoc]

/-- The expected payoff of a one-round game with payoff table `f` under the mixed moves `p`
(player 1) and `q` (player 2). -/
def bil (f : Move → Move → ℝ) (p q : Move → ℝ) : ℝ :=
  ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * f i j

lemma bil_lin_right (f : Move → Move → ℝ) (p q q' : Move → ℝ) (c d : ℝ) :
    bil f p (c • q + d • q') = c • bil f p q + d • bil f p q' := by
  simp only [bil, sum_move, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bil_lin_left (f : Move → Move → ℝ) (p p' q : Move → ℝ) (c d : ℝ) :
    bil f (c • p + d • p') q = c • bil f p q + d • bil f p' q := by
  simp only [bil, sum_move, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma continuous_bil_right (f : Move → Move → ℝ) (p : Move → ℝ) :
    Continuous fun q : Move → ℝ => bil f p q := by
  unfold bil
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_apply j)).mul continuous_const

lemma continuous_bil_left (f : Move → Move → ℝ) (q : Move → ℝ) :
    Continuous fun p : Move → ℝ => bil f p q := by
  unfold bil
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul continuous_const).mul continuous_const

lemma bil_mono {f g : Move → Move → ℝ} {p q : Move → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m)
    (h : ∀ i j, f i j ≤ g i j) : bil f p q ≤ bil g p q := by
  unfold bil
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (hq j))

lemma bil_const {a b : ℕ} {p q : Move → ℝ} (hp : IsMixed a p) (hq : IsMixed b q) (c : ℝ) :
    bil (fun _ _ => c) p q = c := by
  have h1 := hp.2.1
  have h2 := hq.2.1
  rw [sum_move] at h1 h2
  have h3 : bil (fun _ _ => c) p q =
      (p .gather + p .attack + p .defend) * (q .gather + q .attack + q .defend) * c := by
    simp only [bil, sum_move]
    ring
  rw [h3, h1, h2]
  ring

lemma isMixed_gather (e : ℕ) : IsMixed e (fun m => if m = Move.gather then 1 else 0) := by
  refine ⟨fun m => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [sum_move]
    simp
  · intro m hm
    have hne : m ≠ Move.gather := by
      rintro rfl
      simp [Move.cost] at hm
    simp [hne]

lemma nonempty_mixed (e : ℕ) : {p : Move → ℝ | IsMixed e p}.Nonempty :=
  ⟨_, isMixed_gather e⟩

lemma convex_mixed (e : ℕ) : Convex ℝ {p : Move → ℝ | IsMixed e p} := by
  intro p hp q hq c d hc hd hcd
  refine ⟨fun m => ?_, ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hp.1 m)) (mul_nonneg hd (hq.1 m))
  · have h1 := hp.2.1
    have h2 := hq.2.1
    rw [sum_move] at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * h1 + d * h2 + hcd
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp.2.2 m hm, hq.2.2 m hm]
    ring

lemma isClosed_mixed (e : ℕ) : IsClosed {p : Move → ℝ | IsMixed e p} := by
  have h1 : IsClosed {p : Move → ℝ | ∀ m, 0 ≤ p m} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_le continuous_const (continuous_apply m)
  have h2 : IsClosed {p : Move → ℝ | ∑ m ∈ moves, p m = 1} :=
    isClosed_eq (continuous_finsetSum _ fun m _ => continuous_apply m) continuous_const
  have h3 : IsClosed {p : Move → ℝ | ∀ m, e < m.cost → p m = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply m) continuous_const
  exact h1.inter (h2.inter h3)

lemma isCompact_mixed (e : ℕ) : IsCompact {p : Move → ℝ | IsMixed e p} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Move => isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isClosed_mixed e) ?_
  intro p hp m _
  have h1 := hp.2.1
  rw [sum_move] at h1
  have hg := hp.1 Move.gather
  have ha := hp.1 Move.attack
  have hd := hp.1 Move.defend
  refine ⟨hp.1 m, ?_⟩
  cases m <;> linarith

/-- The minimax theorem for the one-round game with payoff table `f` between players with
energies `a` and `b`: there are legal mixed moves `p`, `q` forming a saddle point. -/
lemma exists_saddle (f : Move → Move → ℝ) (a b : ℕ) :
    ∃ p q : Move → ℝ, IsMixed a p ∧ IsMixed b q ∧
      ∀ p' q' : Move → ℝ, IsMixed a p' → IsMixed b q' → bil f p' q ≤ bil f p q' := by
  obtain ⟨q, hq, p, hp, h⟩ := Sion.exists_isSaddlePointOn
    (X := {q : Move → ℝ | IsMixed b q}) (Y := {p : Move → ℝ | IsMixed a p})
    (f := fun q p => bil f p q)
    (nonempty_mixed b) (convex_mixed b) (isCompact_mixed b)
    (fun p _ => (continuous_bil_right f p).continuousOn.lowerSemicontinuousOn)
    (fun p _ => ConvexOn.quasiconvexOn
      ⟨convex_mixed b, fun x _ y _ c d _ _ _ => le_of_eq (bil_lin_right f p x y c d)⟩)
    (convex_mixed a) (nonempty_mixed a) (isCompact_mixed a)
    (fun q _ => (continuous_bil_left f q).continuousOn.upperSemicontinuousOn)
    (fun q _ => ConcaveOn.quasiconcaveOn
      ⟨convex_mixed a, fun x _ y _ c d _ _ _ => ge_of_eq (bil_lin_left f x y q c d)⟩)
  exact ⟨p, q, hp, hq, fun p' q' hp' hq' => h q' hq' p' hp'⟩

lemma exists_val (f : Move → Move → ℝ) (a b : ℕ) :
    ∃ (w : ℝ) (p q : Move → ℝ), IsMixed a p ∧ IsMixed b q ∧
      (∀ q', IsMixed b q' → w ≤ bil f p q') ∧ (∀ p', IsMixed a p' → bil f p' q ≤ w) := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_saddle f a b
  exact ⟨bil f p q, p, q, hp, hq, fun q' hq' => h p q' hp hq', fun p' hp' => h p' q hp' hq⟩

/-- The value of the one-round game with payoff table `f` between players with energies `a`
and `b`. -/
noncomputable def val (a b : ℕ) (f : Move → Move → ℝ) : ℝ :=
  Classical.choose (exists_val f a b)

lemma val_spec (a b : ℕ) (f : Move → Move → ℝ) :
    ∃ p q : Move → ℝ, IsMixed a p ∧ IsMixed b q ∧
      (∀ q', IsMixed b q' → val a b f ≤ bil f p q') ∧
      (∀ p', IsMixed a p' → bil f p' q ≤ val a b f) :=
  Classical.choose_spec (exists_val f a b)

lemma val_mono {a b : ℕ} {f g : Move → Move → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    val a b f ≤ val a b g := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := val_spec a b f
  obtain ⟨p', q', hp', hq', h1', h2'⟩ := val_spec a b g
  calc val a b f ≤ bil f p q' := h1 q' hq'
    _ ≤ bil g p q' := bil_mono hp.1 hq'.1 h
    _ ≤ val a b g := h2' p hp

lemma val_mem {a b : ℕ} {f : Move → Move → ℝ} (h : ∀ i j, f i j ∈ Set.Icc (-1 : ℝ) 1) :
    val a b f ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := val_spec a b f
  constructor
  · calc (-1 : ℝ) = bil (fun _ _ => -1) p q := (bil_const hp hq (-1)).symm
      _ ≤ bil f p q := bil_mono hp.1 hq.1 fun i j => (h i j).1
      _ ≤ val a b f := h2 p hp
  · calc val a b f ≤ bil f p q := h1 q hq
      _ ≤ bil (fun _ _ => 1) p q := bil_mono hp.1 hq.1 fun i j => (h i j).2
      _ = 1 := bil_const hp hq 1

lemma entry_mono {v v' : State → ℝ} (h : ∀ t, v t ≤ v' t) (s : State) (i j : Move) :
    entry v s i j ≤ entry v' s i j := by
  unfold entry
  split
  · exact le_refl _
  · exact le_refl _
  · exact h _

lemma entry_mem {v : State → ℝ} (h : ∀ t, v t ∈ Set.Icc (-1 : ℝ) 1) (s : State) (i j : Move) :
    entry v s i j ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold entry
  split
  · constructor <;> norm_num
  · constructor <;> norm_num
  · exact h _

instance factIcc : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩

/-- The one-round operator on value functions with values in `[-1, 1]`: the new value of a state
is the value of its one-round game with the old values as continuation payoffs. -/
noncomputable def oneRound : (State → Set.Icc (-1 : ℝ) 1) →o (State → Set.Icc (-1 : ℝ) 1) where
  toFun u s :=
    ⟨val s.1 s.2 (entry (fun t => (u t : ℝ)) s), val_mem (entry_mem (fun t => (u t).2) s)⟩
  monotone' := by
    intro u u' h s
    exact val_mono fun i j => entry_mono (fun t => h t) s i j

theorem exists_solution :
    ∃ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ := by
  obtain ⟨u, hu⟩ : ∃ u, oneRound u = u := ⟨_, OrderHom.map_lfp oneRound⟩
  have hv : ∀ s : State, (u s : ℝ) = val s.1 s.2 (entry (fun t => (u t : ℝ)) s) := by
    intro s
    have h := congrArg (fun w : State → Set.Icc (-1 : ℝ) 1 => ((w s : Set.Icc (-1 : ℝ) 1) : ℝ)) hu
    exact h.symm
  choose σ τ hσ hτ h1 h2 using fun s : State => val_spec s.1 s.2 (entry (fun t => (u t : ℝ)) s)
  refine ⟨fun t => (u t : ℝ), σ, τ, fun s => abs_le.mpr (u s).2, fun s => ⟨hσ s, hτ s, ?_, ?_⟩⟩
  · intro q hq
    exact (hv s).le.trans (h1 s q hq)
  · intro p hp
    exact (h2 s p hp).trans (hv s).ge

end OMA.H_mo_503445_exists

theorem OMA.solution : OMA.R_mo_503445_R1.H1 :=
  OMA.H_mo_503445_exists.exists_solution
