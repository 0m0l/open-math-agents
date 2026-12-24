import OMAStatements.S_mo_431054
import Mathlib.Logic.Equiv.List
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order.Compact

/-!
# Fixed payoffs and coherent matrices of plays
Credit: @shalunov

For Schweber's determinacy number, one payoff defeats every strategy family
of size below the cofinality of the dominating number, and every eventually
bounded family, on both sides. The compact-cover recursion proves this statement
in ZFC. Singletons recover the cofinality-of-the-continuum lower bound discussed
by Patrick Lutz and Joel David Hamkins at https://mathoverflow.net/questions/431054.

In the remaining range we remove the payoff and both responding strategies
from the existence assertion. A matrix of paths suffices, with prefix coherence
along rows and columns and a finite disagreement test in each cell. Conversely
any hard payoff produces such a matrix. No assertion here supplies matrices at
all remaining cardinals.
-/

namespace OMA.R_mo_431054_R2

open Cardinal Set Order OMA.S_mo_431054

/-- One payoff defeats all small families and all eventually bounded families of strategy
codes. The same payoff works for both players and for every family covered by either clause. -/
def H1 : Prop := ∀ coding : (ℕ → ℕ) ≃ₜ Strategy,
  let d := sInf {μ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), #F = μ ∧
    ∀ x : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n ≥ N, x n ≤ g n}
  let P := fun S : Set Strategy => #S < d.ord.cof ∨
    ∃ g : ℕ → ℕ, ∀ s ∈ S, ∃ N, ∀ n ≥ N, coding.symm s n ≤ g n
  ∃ A : Set (ℕ → ℕ),
    (∀ S : Set Strategy, P S → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
    (∀ T : Set Strategy, P T → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A)

/-- Beyond both cofinality bounds the residual object is a matrix of paths. At even
turns its columns must respect shared prefixes, and at odd turns its rows must do so.
In each tested cell every member of one family must disagree at a finite turn of its own. -/
def H2 : Prop :=
  let d := sInf {μ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), #F = μ ∧
    ∀ x : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n ≥ N, x n ≤ g n}
  ∀ κ : Cardinal.{0}, (𝔠 : Cardinal.{0}).ord.cof ≤ κ → d.ord.cof ≤ κ → κ < 𝔠 →
    ∃ z : Set Strategy → Set Strategy → ℕ → ℕ,
      (∀ S S' T n, n % 2 = 0 →
        (List.range n).map (z S T) = (List.range n).map (z S' T) → z S T n = z S' T n) ∧
      (∀ S T T' n, n % 2 ≠ 0 →
        (List.range n).map (z S T) = (List.range n).map (z S T') → z S T n = z S T' n) ∧
      (∀ S T : Set Strategy, #S ≤ κ → #T ≤ κ →
        (∀ s ∈ S, ∃ n, n % 2 = 0 ∧ s ((List.range n).map (z S T)) ≠ z S T n) ∨
        (∀ t ∈ T, ∃ n, n % 2 ≠ 0 ∧ t ((List.range n).map (z S T)) ≠ z S T n))

theorem history_length (s t : Strategy) (n : ℕ) : (history s t n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

theorem even_fixed (r : ℕ → ℕ) (t : Strategy) : (fun n => play (fun h => r (h.length / 2)) t (2 * n)) = r := by
  funext n
  simp [play, history_length]

theorem odd_fixed (s : Strategy) (r : ℕ → ℕ) : (fun n => play s (fun h => r (h.length / 2)) (2 * n + 1)) = r := by
  funext n
  simp [play, history_length, Nat.add_div]

/-- Changing both strategies continuously changes their complete play. -/
theorem continuous_joint_play : Continuous (fun p : Strategy × Strategy => play p.1 p.2) := by
  let : TopologicalSpace (List ℕ) := ⊥
  let : DiscreteTopology (List ℕ) := ⟨rfl⟩
  have hEval : Continuous (fun z : Strategy × List ℕ => z.1 z.2) :=
    continuous_prod_of_discrete_right.mpr fun h => continuous_apply h
  have hhist (n : ℕ) : Continuous (fun p : Strategy × Strategy => history p.1 p.2 n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      have hadd : Continuous (fun z : List ℕ × ℕ => z.1 ++ [z.2]) := continuous_of_discreteTopology
      by_cases hn : n % 2 = 0
      · simp only [history, hn, if_true]
        exact hadd.comp (ih.prodMk (hEval.comp (continuous_fst.prodMk ih)))
      · simp only [history, hn, if_false]
        exact hadd.comp (ih.prodMk (hEval.comp (continuous_snd.prodMk ih)))
  apply continuous_pi
  intro n
  by_cases hn : n % 2 = 0
  · simp only [play, hn, if_true]
    exact hEval.comp (continuous_fst.prodMk (hhist n))
  · simp only [play, hn, if_false]
    exact hEval.comp (continuous_snd.prodMk (hhist n))

theorem continuous_even_vary (t : Strategy) :
    Continuous (fun s : Strategy => (fun n => play s t (2 * n))) :=
  continuous_pi fun n => (continuous_apply (2*n)).comp
    (continuous_joint_play.comp (continuous_id.prodMk continuous_const))

theorem continuous_odd_vary (s : Strategy) :
    Continuous (fun t : Strategy => (fun n => play s t (2 * n + 1))) :=
  continuous_pi fun n => (continuous_apply (2*n+1)).comp
    (continuous_joint_play.comp (continuous_const.prodMk continuous_id))

/-- At stage i of an initial ordinal, even the square of the inclusive
initial segment is small. No regularity assumption on λ is needed. -/
theorem square_initial_small (μ : Cardinal.{0}) (hinf : ℵ₀ ≤ μ)
    (i : μ.ord.ToType) : #((Iic i) × (Iic i)) < μ := by
  have hI := mk_Iic_lt i (by simp) (by simpa using hinf)
  rw [mk_toType, card_ord] at hI
  simp only [mk_prod, lift_id]
  exact mul_lt_of_lt hinf hI hI

/-- A family of image blocks seen at an inclusive stage cannot cover the
space if strictly fewer than λ members of the ideal never cover it. -/
theorem omit_continuous_blocks (μ : Cardinal.{0}) (hinf : ℵ₀ ≤ μ)
    (J : Set (Set (ℕ → ℕ))) (C : μ.ord.ToType → Set (ℕ → ℕ))
    (hC : ∀ k, C k ∈ J)
    (hmin : ∀ U : Set (Set (ℕ → ℕ)), U ⊆ J → #U < μ → ⋃₀ U ≠ Set.univ)
    (himage : ∀ D ∈ J, ∀ g : (ℕ → ℕ) → (ℕ → ℕ), Continuous g → g '' D ∈ J)
    (i : μ.ord.ToType) (g : μ.ord.ToType → (ℕ → ℕ) → (ℕ → ℕ))
    (hg : ∀ j, Continuous (g j)) :
    ∃ w : ℕ → ℕ, ∀ j ≤ i, ∀ k ≤ i, ∀ z ∈ C k, g j z ≠ w := by
  let block (q : (Iic i) × (Iic i)) := g q.1.1 '' C q.2.1
  have hsub : range block ⊆ J := by
    rintro _ ⟨q, rfl⟩
    exact himage _ (hC _) _ (hg _)
  have hsmall := mk_range_le (f := block) |>.trans_lt (square_initial_small μ hinf i)
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).mp (hmin _ hsub hsmall)
  refine ⟨w, ?_⟩
  rintro j hj k hk z hz rfl
  apply hw
  exact mem_sUnion.mpr ⟨block (⟨j, hj⟩, ⟨k, hk⟩), mem_range_self _, z, hz, rfl⟩

/-- Fewer than cf λ indices of a λ-indexed cover are bounded together. -/
theorem small_set_covered_by_stage {P : Type} (κ μ : Cardinal.{0})
    (hκ : κ < μ.ord.cof) (C : μ.ord.ToType → Set P)
    (hc : ∀ p, ∃ j, p ∈ C j) (S : Set P) (hS : #S ≤ κ) :
    ∃ i : μ.ord.ToType, ∀ s ∈ S, ∃ j ≤ i, s ∈ C j := by
  choose rank hrank using fun s : S => hc s.val
  have hnc : ¬ IsCofinal (range rank) := by
    intro hcof
    have h := Order.cof_le hcof
    rw [Ordinal.cof_toType] at h
    exact hκ.not_ge ((h.trans mk_range_le).trans hS)
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hnc
  exact ⟨i, fun s hs => ⟨rank ⟨s, hs⟩, (hi _ (mem_range_self _)).le, hrank ⟨s, hs⟩⟩⟩

/-- Diagonalize simultaneously against two covers by blocks of strategies.
The two projections may be omitted one at a time; after a move is chosen,
its opposing coordinate at the same stage is included in the second test. -/
theorem payoff_of_predicate_cover_avoidance {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (P : Set Strategy → Prop) (B : I → Set Strategy)
    (hcover : ∀ S : Set Strategy, P S → ∃ i, S ⊆ B i)
    (hx : ∀ (i : I) (v : I → ℕ → ℕ), ∃ u : ℕ → ℕ, ∀ j ≤ i, ∀ s ∈ B j,
      (fun n => play s (fun h => v j (h.length / 2)) (2 * n)) ≠ u)
    (hy : ∀ (i : I) (u : I → ℕ → ℕ), ∃ v : ℕ → ℕ, ∀ j < i, ∀ t ∈ B j,
      (fun n => play (fun h => u j (h.length / 2)) t (2 * n + 1)) ≠ v) :
    ∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, P S → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, P T → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A) := by
  classical
  let fixed (r : ℕ → ℕ) : Strategy := fun h => r (h.length / 2)
  let evenMoves (z : ℕ → ℕ) : ℕ → ℕ := fun n => z (2 * n)
  let oddMoves (z : ℕ → ℕ) : ℕ → ℕ := fun n => z (2 * n + 1)
  let Z := (ℕ → ℕ) × (ℕ → ℕ)
  let separated (i : I) (p : (j : I) → j < i → Z) (w : Z) : Prop :=
    (∀ j (h : j < i), ∀ s ∈ B j, evenMoves (play s (fixed (p j h).2)) ≠ w.1) ∧
    (∀ s ∈ B i, evenMoves (play s (fixed w.2)) ≠ w.1) ∧
    (∀ j (h : j < i), ∀ t ∈ B j, oddMoves (play (fixed (p j h).1) t) ≠ w.2)
  have step (i : I) (p : (j : I) → j < i → Z) : ∃ w, separated i p w := by
    let old (j : I) : Z := if h : j < i then p j h else (fun _ => 0, fun _ => 0)
    obtain ⟨v, hv⟩ := hy i (fun j => (old j).1)
    let oddSeq (j : I) := if j = i then v else (old j).2
    obtain ⟨u, hu⟩ := hx i oddSeq
    refine ⟨(u,v), ?_, ?_, ?_⟩
    · intro j h s hs
      simpa only [oddSeq, if_neg h.ne, old, dif_pos h] using hu j h.le s hs
    · intro s hs
      simpa only [oddSeq, if_pos rfl] using hu i le_rfl s hs
    · intro j h t ht
      simpa only [old, dif_pos h] using hv j h t ht
  let choosePair (i : I) (p : (j : I) → j < i → Z) : Z := (step i p).choose
  let g : I → Z := wellFounded_lt.fix choosePair
  have hg (i : I) : separated i (fun j _ => g j) (g i) := by
    have hi : g i = choosePair i (fun j _ => g j) := wellFounded_lt.fix_eq choosePair i
    rw [hi]
    exact (step i _).choose_spec
  let A : Set (ℕ → ℕ) := {z | ∃ i, ∃ t ∈ B i, z = play (fixed (g i).1) t}
  refine ⟨A, ?_, ?_⟩
  · intro S hS
    obtain ⟨j, hj⟩ := hcover S hS
    refine ⟨fixed (g j).2, ?_⟩
    intro s hs hwin
    obtain ⟨i, t, ht, he⟩ := hwin
    have heven := (congrArg evenMoves he).trans (even_fixed (g i).1 t)
    rcases lt_trichotomy j i with h | h | h
    · exact (hg i).1 j h s (hj hs) heven
    · subst j
      exact (hg i).2.1 s (hj hs) heven
    · exact (hg j).2.2 i h t ht ((congrArg oddMoves he.symm).trans (odd_fixed s (g j).2))
  · intro T hT
    obtain ⟨i, hi⟩ := hcover T hT
    exact ⟨fixed (g i).1, fun t ht => ⟨i,t,hi ht,rfl⟩⟩

/-- For a block cover by a class closed under continuous images, one payoff
defeats each strategy family contained in an initial segment of the cover. -/
theorem payoff_of_predicate_continuous_cover (e : (ℕ → ℕ) ≃ₜ Strategy)
    (P : Set Strategy → Prop)
    (μ : Cardinal.{0}) (hinf : ℵ₀ ≤ μ)
    (J : Set (Set (ℕ → ℕ))) (C : μ.ord.ToType → Set (ℕ → ℕ))
    (hC : ∀ k, C k ∈ J)
    (hstage : ∀ S : Set Strategy, P S → ∃ i, ∀ s ∈ S, ∃ k ≤ i, e.symm s ∈ C k)
    (hmin : ∀ U : Set (Set (ℕ → ℕ)), U ⊆ J → #U < μ → ⋃₀ U ≠ Set.univ)
    (himage : ∀ D ∈ J, ∀ g : (ℕ → ℕ) → (ℕ → ℕ), Continuous g → g '' D ∈ J) :
    ∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, P S → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, P T → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A) := by
  let raw (k : μ.ord.ToType) : Set Strategy := e.symm ⁻¹' C k
  let B (i : μ.ord.ToType) : Set Strategy := {s | ∃ k ≤ i, s ∈ raw k}
  apply payoff_of_predicate_cover_avoidance P B
  · exact hstage
  · intro i v
    let g (j : μ.ord.ToType) (z : ℕ → ℕ) := fun n =>
      play (e z) (fun h => v j (h.length / 2)) (2 * n)
    obtain ⟨w, hw⟩ := omit_continuous_blocks μ hinf J C hC hmin himage i g
      (fun j => (continuous_even_vary _).comp e.continuous)
    refine ⟨w, ?_⟩
    intro j hji s hs
    obtain ⟨k, hkj, hk⟩ := hs
    have h := hw j hji k (hkj.trans hji) (e.symm s) hk
    simpa only [g, Homeomorph.apply_symm_apply] using h
  · intro i u
    let g (j : μ.ord.ToType) (z : ℕ → ℕ) := fun n =>
      play (fun h => u j (h.length / 2)) (e z) (2 * n + 1)
    obtain ⟨w, hw⟩ := omit_continuous_blocks μ hinf J C hC hmin himage i g
      (fun j => (continuous_odd_vary _).comp e.continuous)
    refine ⟨w, ?_⟩
    intro j hji t ht
    obtain ⟨k, hkj, hk⟩ := ht
    have h := hw j hji.le k (hkj.trans hji.le) (e.symm t) hk
    simpa only [g, Homeomorph.apply_symm_apply] using h

/-- The singleton cover recovers the ZFC lower bound given by cf(𝔠). -/
theorem payoff_below_cofinality_continuum (κ : Cardinal.{0}) (hκ : κ < (𝔠 : Cardinal.{0}).ord.cof) :
    ∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, #S ≤ κ → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, #T ≤ κ → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A) := by
  classical
  have hcard : #(ℕ → ℕ) = 𝔠 := by
    rw [mk_arrow, lift_id, mk_nat, aleph0_power_aleph0]
  have heq : #(𝔠 : Cardinal.{0}).ord.ToType = #(ℕ → ℕ) := by rw [mk_toType, card_ord, hcard]
  let e : (𝔠 : Cardinal.{0}).ord.ToType ≃ (ℕ → ℕ) := (Cardinal.eq.mp heq).some
  let J : Set (Set (ℕ → ℕ)) := range fun x => {x}
  let coding : (ℕ → ℕ) ≃ₜ Strategy :=
    Homeomorph.piCongrLeft (Y := fun _ => ℕ) (Denumerable.eqv (List ℕ)).symm
  apply payoff_of_predicate_continuous_cover coding (fun S => #S ≤ κ)
    𝔠 aleph0_lt_continuum.le J (fun i => {e i})
  · exact fun i => ⟨e i, rfl⟩
  · intro S hS
    apply small_set_covered_by_stage κ 𝔠 hκ (fun i => coding.symm ⁻¹' {e i}) _ S hS
    intro s
    exact ⟨e.symm (coding.symm s), mem_singleton_iff.mpr (e.apply_symm_apply _).symm⟩
  · intro U hU hsmall hfull
    have hsingle (x : ℕ → ℕ) : {x} ∈ U := by
      have hx : x ∈ ⋃₀ U := hfull.symm ▸ mem_univ x
      obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
      obtain ⟨y, rfl⟩ := hU hD
      rwa [mem_singleton_iff.mp hxD]
    let f (x : ℕ → ℕ) : U := ⟨{x}, hsingle x⟩
    have inj : Function.Injective f := fun _ _ h => singleton_injective (congrArg Subtype.val h)
    exact (hcard ▸ mk_le_of_injective inj).not_gt hsmall
  · rintro D ⟨z, rfl⟩ g _
    exact ⟨g z, image_singleton.symm⟩

/-- A single payoff refutes every family of fewer than cf(d) strategies as well
as every eventually bounded family of strategies, independently of its size. -/
theorem payoff_against_small_or_bounded_families (coding : (ℕ → ℕ) ≃ₜ Strategy)
    (hu : ∀ {S : Set (ℕ → ℕ)} (g : ℕ → ℕ), (∀ x ∈ S, ∃ N, ∀ n ≥ N, x n ≤ g n) →
      ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f →
        ∃ h : ℕ → ℕ, ∀ y ∈ f '' S, ∃ N, ∀ n ≥ N, y n ≤ h n) :
    let d := sInf {μ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), #F = μ ∧
      ∀ x : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n ≥ N, x n ≤ g n}
    let P := fun S : Set Strategy => #S < d.ord.cof ∨
      ∃ g : ℕ → ℕ, ∀ s ∈ S, ∃ N, ∀ n ≥ N, coding.symm s n ≤ g n
    ∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, P S → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, P T → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A) := by
  classical
  let cardSet : Set Cardinal.{0} := {μ | ∃ F : Set (ℕ → ℕ), #F = μ ∧
    ∀ x : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n ≥ N, x n ≤ g n}
  let d := sInf cardSet
  have hnonempty : cardSet.Nonempty :=
    ⟨_, Set.univ, rfl, fun x => ⟨x, trivial, 0, fun _ _ => le_rfl⟩⟩
  obtain ⟨F, hF, hdom⟩ : ∃ F : Set (ℕ → ℕ), #F = d ∧
      ∀ x : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n ≥ N, x n ≤ g n := csInf_mem hnonempty
  have hinf : ℵ₀ ≤ d := by
    by_contra! hfin
    have : Finite F := Cardinal.mk_lt_aleph0_iff.mp (hF.trans_lt hfin)
    let _ := Fintype.ofFinite F
    let x (n : ℕ) := (Finset.univ.sup fun g : F => g.1 n) + 1
    obtain ⟨g, hg, N, hN⟩ := hdom x
    have hgN : g N ≤ Finset.univ.sup (fun z : F => z.1 N) :=
      Finset.le_sup (f := fun z : F => z.1 N) (Finset.mem_univ ⟨g, hg⟩)
    have hz := hN N le_rfl
    change (Finset.univ.sup fun z : F => z.1 N) + 1 ≤ g N at hz
    omega
  obtain ⟨e⟩ : Nonempty (d.ord.ToType ≃ F) :=
    Cardinal.eq.mp ((Cardinal.mk_ord_toType d).trans hF.symm)
  let D (i : d.ord.ToType) := (e i).val
  have hD (x : ℕ → ℕ) : ∃ k N, ∀ n ≥ N, x n ≤ D k n := by
    obtain ⟨g, hg, h⟩ := hdom x
    refine ⟨e.symm ⟨g, hg⟩, ?_⟩
    simpa [D] using h
  let P := fun S : Set Strategy => #S < d.ord.cof ∨
    ∃ g : ℕ → ℕ, ∀ s ∈ S, ∃ N, ∀ n ≥ N, coding.symm s n ≤ g n
  let J : Set (Set (ℕ → ℕ)) := {S | ∃ g : ℕ → ℕ, ∀ x ∈ S, ∃ N, ∀ n ≥ N, x n ≤ g n}
  let C (k : d.ord.ToType) : Set (ℕ → ℕ) := {x | ∃ N, ∀ n ≥ N, x n ≤ D k n}
  have hC (k) : C k ∈ J := ⟨D k, fun _ hx => hx⟩
  have hstage (S : Set Strategy) (h : P S) :
      ∃ i : d.ord.ToType, ∀ s ∈ S, ∃ k ≤ i, coding.symm s ∈ C k := by
    rcases h with hc | ⟨g, hg⟩
    · apply small_set_covered_by_stage (#S) d hc
        (fun k => coding.symm ⁻¹' C k) _ S le_rfl
      exact fun s => hD (coding.symm s)
    · obtain ⟨k, M, hM⟩ := hD g
      refine ⟨k, ?_⟩
      intro s hs
      obtain ⟨N, hN⟩ := hg s hs
      refine ⟨k, le_rfl, max N M, ?_⟩
      intro n hn
      exact (hN n ((le_max_left _ _).trans hn)).trans (hM n ((le_max_right _ _).trans hn))
  have hmin (U : Set (Set (ℕ → ℕ))) (hU : U ⊆ J) (hcard : #U < d) :
      ⋃₀ U ≠ Set.univ := by
    intro heq
    choose b hb using fun u : U => hU u.2
    have hdomB : ∀ x : ℕ → ℕ, ∃ g ∈ Set.range b, ∃ N, ∀ n ≥ N, x n ≤ g n := by
      intro x
      have hmem : x ∈ ⋃₀ U := heq ▸ Set.mem_univ _
      obtain ⟨s, hs, hxs⟩ := hmem
      exact ⟨b ⟨s,hs⟩, ⟨_,rfl⟩, hb ⟨s,hs⟩ x hxs⟩
    have hPm : #(Set.range b) ∈ cardSet := ⟨_, rfl, hdomB⟩
    exact (not_le_of_gt (Cardinal.mk_range_le (f := b) |>.trans_lt hcard))
      (csInf_le (OrderBot.bddBelow _) hPm)
  have himage (S : Set (ℕ → ℕ)) (hS : S ∈ J) (f : (ℕ → ℕ) → (ℕ → ℕ))
      (hf : Continuous f) : f '' S ∈ J := by
    obtain ⟨g, hg⟩ := hS
    exact hu g hg f hf
  exact payoff_of_predicate_continuous_cover coding P d hinf J C hC hstage hmin himage

/-- Every continuous Baire-space image of an eventually bounded set
is eventually bounded. Compact boxes give a pointwise bound for each
finite relaxation of the original bound. -/
theorem bounded_image_of_continuous {S : Set (ℕ → ℕ)}
    (g : ℕ → ℕ) (hS : ∀ x ∈ S, ∃ N, ∀ n ≥ N, x n ≤ g n)
    (f : (ℕ → ℕ) → (ℕ → ℕ)) (hf : Continuous f) :
    ∃ h : ℕ → ℕ, ∀ y ∈ f '' S, ∃ N, ∀ n ≥ N, y n ≤ h n := by
  classical
  let K (m : ℕ) : Set (ℕ → ℕ) := {x | ∀ n, x n ≤ max m (g n)}
  have hK (m : ℕ) : IsCompact (K m) :=
    isCompact_pi_infinite (s := fun n : ℕ => Iic (max m (g n))) fun n =>
      (Set.finite_Iic _).isCompact
  have hpiece (m n : ℕ) : ∃ b : ℕ, ∀ x ∈ K m, f x n ≤ b := by
    have hb := (hK m).bddAbove_image ((continuous_apply n).comp hf).continuousOn
    obtain ⟨b, hb⟩ := hb
    exact ⟨b, fun x hx => hb ⟨x, hx, rfl⟩⟩
  choose b hb using hpiece
  refine ⟨fun n => (Finset.range (n+1)).sup (fun j => b j n), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨N, hN⟩ := hS x hx
  let m := (Finset.range N).sup x
  have hxK : x ∈ K m := by
    intro n
    by_cases hn : n < N
    · exact (Finset.le_sup (f := x) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
    · exact (hN _ (by omega)).trans (le_max_right _ _)
  refine ⟨m, fun n hmn => (hb m n x hxK).trans ?_⟩
  exact Finset.le_sup (f := fun j => b j n) (Finset.mem_range.mpr (by omega))

private theorem history_succ_play (u v : Strategy) (n : ℕ) :
    history u v (n + 1) = history u v n ++ [play u v n] := rfl

private theorem same_history_of_play_eq {s b a t : Strategy} (h : play s b = play a t)
    (n : ℕ) : history s b n = history a t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history_succ_play, ih, h]

/-- Two cross-plays meet precisely when neither alternate strategy deviates along
the run of the two reference strategies at any of its own turns. -/
theorem cross_play_eq_iff_trace (s b a t : Strategy) :
    play s b = play a t ↔
      (∀ n, n % 2 = 0 → s (history a b n) = a (history a b n)) ∧
      (∀ n, n % 2 ≠ 0 → t (history a b n) = b (history a b n)) := by
  constructor
  · intro h
    have hhist := same_history_of_play_eq h
    have href (n : ℕ) : history s b n = history a b n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [history_succ_play, ih]
        congr 1
        by_cases hn : n % 2 = 0
        · simpa only [play, hn, if_true, ← hhist n, ih, List.cons.injEq, true_and, and_true] using congrFun h n
        · simp only [play, hn, if_false, ih]
    constructor
    · intro n hn
      simpa only [play, hn, if_true, ← hhist n, href n] using congrFun h n
    · intro n hn
      simpa only [play, hn, if_false, ← hhist n, href n] using (congrFun h n).symm
  · rintro ⟨hS, hT⟩
    have hist (n : ℕ) : history s b n = history a b n ∧ history a t n = history a b n := by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        obtain ⟨he, ho⟩ := ih
        by_cases hn : n % 2 = 0
        · simp only [history, he, ho, hn, if_true, hS n hn, and_self]
        · simp only [history, he, ho, hn, if_false, hT n hn, and_self]
    funext n
    obtain ⟨he, ho⟩ := hist n
    by_cases hn : n % 2 = 0
    · simp only [play, he, ho, hn, if_true, hS n hn]
    · simp only [play, he, ho, hn, if_false, hT n hn]

theorem cross_play_ne_iff_trace (s b a t : Strategy) :
    play s b ≠ play a t ↔
      (∃ n, n % 2 = 0 ∧ s (history a b n) ≠ a (history a b n)) ∨
      (∃ n, n % 2 ≠ 0 ∧ t (history a b n) ≠ b (history a b n)) := by
  classical
  rw [ne_eq, cross_play_eq_iff_trace]
  rw [not_and_or]
  simp only [not_forall, exists_prop]

/-- The rows and columns choose strategies. At their common run, one whole tested
family must deviate at a finite prefix on its own side. -/
theorem payoff_iff_finite_trace (κ : Cardinal.{0}) :
    (∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, #S ≤ κ → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, #T ≤ κ → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A)) ↔
    ∃ α β : Set Strategy → Strategy, ∀ S T : Set Strategy, #S ≤ κ → #T ≤ κ →
      (∀ s ∈ S, ∃ n, n % 2 = 0 ∧
        s (history (α T) (β S) n) ≠ α T (history (α T) (β S) n)) ∨
      (∀ t ∈ T, ∃ n, n % 2 ≠ 0 ∧
        t (history (α T) (β S) n) ≠ β S (history (α T) (β S) n)) := by
  classical
  constructor
  · rintro ⟨A, hI, hII⟩
    have row (S : Set Strategy) : ∃ b : Strategy, #S ≤ κ → ∀ s ∈ S, play s b ∉ A := by
      by_cases h : #S ≤ κ
      · obtain ⟨b, hb⟩ := hI S h
        exact ⟨b, fun _ => hb⟩
      · exact ⟨fun _ => 0, fun h' => (h h').elim⟩
    have col (T : Set Strategy) : ∃ a : Strategy, #T ≤ κ → ∀ t ∈ T, play a t ∈ A := by
      by_cases h : #T ≤ κ
      · obtain ⟨a, ha⟩ := hII T h
        exact ⟨a, fun _ => ha⟩
      · exact ⟨fun _ => 0, fun h' => (h h').elim⟩
    choose β hβ using row
    choose α hα using col
    refine ⟨α, β, ?_⟩
    intro S T hS hT
    apply Classical.or_iff_not_imp_left.mpr
    intro h
    push Not at h
    obtain ⟨s, hs, hn⟩ := h
    intro t ht
    have hne : play s (β S) ≠ play (α T) t := fun hEq =>
      hβ S hS s hs (hEq ▸ hα T hT t ht)
    rcases (cross_play_ne_iff_trace s (β S) (α T) t).mp hne with ⟨n, he, hne⟩ | ho
    · exact (hne (hn n he)).elim
    · exact ho
  · rintro ⟨α, β, h⟩
    let A : Set (ℕ → ℕ) := {z | ∃ T : Set Strategy, #T ≤ κ ∧ ∃ t ∈ T, z = play (α T) t}
    refine ⟨A, ?_, ?_⟩
    · intro S hS
      refine ⟨β S, ?_⟩
      intro s hs hwin
      obtain ⟨T, hT, t, ht, heq⟩ := hwin
      apply (cross_play_ne_iff_trace s (β S) (α T) t).mpr _ heq
      exact (h S T hS hT).imp (fun h => h s hs) (fun h => h t ht)
    · intro T hT
      exact ⟨α T, fun t ht => ⟨T, hT, t, ht, rfl⟩⟩

theorem history_prefix (a b : Strategy) (n : ℕ) :
    history a b n = (List.range n).map (play a b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change history a b n ++ [play a b n] = (List.range (n+1)).map (play a b)
    simp [List.range_succ, ih]

private theorem interpolate {I : Type} (x : I → ℕ → ℕ) (P : ℕ → Prop)
    (hc : ∀ (i j : I) (n : ℕ), P n →
      (List.range n).map (x i) = (List.range n).map (x j) → x i n = x j n) :
    ∃ f : Strategy, ∀ (i : I) (n : ℕ), P n →
      f ((List.range n).map (x i)) = x i n := by
  classical
  let f (h : List ℕ) : ℕ :=
    if hw : ∃ i, (List.range h.length).map (x i) = h then x hw.choose h.length else 0
  refine ⟨f, ?_⟩
  intro i n hn
  have hw : ∃ j, (List.range n).map (x j) = (List.range n).map (x i) := ⟨i, rfl⟩
  simp only [f, List.length_map, List.length_range, dif_pos hw]
  exact hc _ _ n hn hw.choose_spec

/-- An outcome matrix is realizable by one first-player strategy per column and
one second-player strategy per row exactly when the next moves agree on common
prefixes in the corresponding column or row at that player's turns. -/
theorem realization_iff (z : Set Strategy → Set Strategy → ℕ → ℕ) :
    (∃ α β : Set Strategy → Strategy, ∀ S T, play (α T) (β S) = z S T) ↔
    (∀ S S' T n, n % 2 = 0 →
      (List.range n).map (z S T) = (List.range n).map (z S' T) → z S T n = z S' T n) ∧
    (∀ S T T' n, n % 2 ≠ 0 →
      (List.range n).map (z S T) = (List.range n).map (z S T') → z S T n = z S T' n) := by
  classical
  constructor
  · rintro ⟨α, β, hz⟩
    constructor
    · intro S S' T n hn hp
      simp only [← hz, ← history_prefix] at hp ⊢
      simp only [play, hn, if_true, hp]
    · intro S T T' n hn hp
      simp only [← hz, ← history_prefix] at hp ⊢
      simp only [play, hn, if_false, hp]
  · rintro ⟨he, ho⟩
    choose α hα using fun T => interpolate (fun S => z S T) (fun n => n % 2 = 0)
      (fun S S' n => he S S' T n)
    choose β hβ using fun S => interpolate (z S) (fun n => n % 2 ≠ 0) (ho S)
    refine ⟨α, β, ?_⟩
    intro S T
    have hist (n : ℕ) : history (α T) (β S) n = (List.range n).map (z S T) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        by_cases hn : n % 2 = 0
        · simp only [history, ih, hn, if_true, hα T S n hn, List.range_succ, List.map_append,
            List.map_cons, List.map_nil]
        · simp only [history, ih, hn, if_false, hβ S T n hn, List.range_succ, List.map_append,
            List.map_cons, List.map_nil]
    funext n
    by_cases hn : n % 2 = 0
    · simpa only [play, hn, if_true, hist] using hα T S n hn
    · simpa only [play, hn, if_false, hist] using hβ S T n hn

private theorem even_deviation (s a b : Strategy) :
    (∃ n, n % 2 = 0 ∧ s (history a b n) ≠ a (history a b n)) ↔
    (∃ n, n % 2 = 0 ∧ s ((List.range n).map (play a b)) ≠ play a b n) := by
  constructor <;> rintro ⟨n, he, h⟩ <;>
    exact ⟨n, he, by simpa only [← history_prefix, play, he, if_true] using h⟩

private theorem odd_deviation (t a b : Strategy) :
    (∃ n, n % 2 ≠ 0 ∧ t (history a b n) ≠ b (history a b n)) ↔
    (∃ n, n % 2 ≠ 0 ∧ t ((List.range n).map (play a b)) ≠ play a b n) := by
  constructor <;> rintro ⟨n, ho, h⟩ <;>
    exact ⟨n, ho, by simpa only [← history_prefix, play, ho, if_false] using h⟩

/-- A hard game exists precisely when a single matrix of reals has row and
column consistency on finite prefixes and each cell separates the two families
by a deviation on at least one side. -/
theorem payoff_iff_coherent_matrix (κ : Cardinal.{0}) :
    (∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, #S ≤ κ → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, #T ≤ κ → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A)) ↔
    ∃ z : Set Strategy → Set Strategy → ℕ → ℕ,
      (∀ S S' T n, n % 2 = 0 →
        (List.range n).map (z S T) = (List.range n).map (z S' T) → z S T n = z S' T n) ∧
      (∀ S T T' n, n % 2 ≠ 0 →
        (List.range n).map (z S T) = (List.range n).map (z S T') → z S T n = z S T' n) ∧
      ∀ S T : Set Strategy, #S ≤ κ → #T ≤ κ →
        (∀ s ∈ S, ∃ n, n % 2 = 0 ∧ s ((List.range n).map (z S T)) ≠ z S T n) ∨
        (∀ t ∈ T, ∃ n, n % 2 ≠ 0 ∧ t ((List.range n).map (z S T)) ≠ z S T n) := by
  classical
  rw [payoff_iff_finite_trace]
  constructor
  · rintro ⟨α, β, h⟩
    let z (S T : Set Strategy) := play (α T) (β S)
    obtain ⟨he, ho⟩ := (realization_iff z).mp ⟨α, β, fun _ _ => rfl⟩
    refine ⟨z, he, ho, ?_⟩
    intro S T hS hT
    simpa only [z, ← even_deviation, ← odd_deviation] using h S T hS hT
  · rintro ⟨z, he, ho, h⟩
    obtain ⟨α, β, hz⟩ := (realization_iff z).mpr ⟨he, ho⟩
    refine ⟨α, β, ?_⟩
    intro S T hS hT
    simpa only [← hz, ← even_deviation, ← odd_deviation] using h S T hS hT

/-- The compact-cover construction proves the first hypothesis unconditionally. -/
theorem fixed_payoff : H1 := by
  intro coding
  exact payoff_against_small_or_bounded_families coding bounded_image_of_continuous

theorem main : H1 → H2 → type_of% @OMA.S_mo_431054.main := by
  intro h₁ h₂ κ hκ
  let d := sInf {μ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), #F = μ ∧
    ∀ x : ℕ → ℕ, ∃ g ∈ F, ∃ N, ∀ n ≥ N, x n ≤ g n}
  by_cases hc : κ < (𝔠 : Cardinal.{0}).ord.cof
  · exact payoff_below_cofinality_continuum κ hc
  by_cases hd : κ < d.ord.cof
  · let coding : (ℕ → ℕ) ≃ₜ Strategy :=
      Homeomorph.piCongrLeft (Y := fun _ => ℕ) (Denumerable.eqv (List ℕ)).symm
    obtain ⟨A, hI, hII⟩ := h₁ coding
    exact ⟨A, fun S hS => hI S (Or.inl (hS.trans_lt hd)),
      fun T hT => hII T (Or.inl (hT.trans_lt hd))⟩
  exact (payoff_iff_coherent_matrix κ).2 (h₂ κ (le_of_not_gt hc) (le_of_not_gt hd) hκ)

/-- The local matrix condition is necessary as well as sufficient. -/
theorem residual_iff : H2 ↔ type_of% @OMA.S_mo_431054.main := by
  constructor
  · exact main fixed_payoff
  · intro h κ _ _ hκ
    exact (payoff_iff_coherent_matrix κ).1 (h κ hκ)

end OMA.R_mo_431054_R2
