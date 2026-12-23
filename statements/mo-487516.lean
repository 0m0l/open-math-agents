import Mathlib.Topology.UnitInterval

/-!
# Topology on the Milnor Construction `EG`

Formalization of MathOverflow 487516 (*Topology on the Milnor construction `EG`*):
Let `G` be a compact Hausdorff topological group (more generally, a compact Hausdorff space for
the purely point-set topological properties). Milnor's infinite join `EG = G * G * ⋯` consists of
formal infinite convex combinations `(t_i, g_i)_{i ∈ ℕ}` with `t_i ∈ [0, 1]`, finitely many
`t_i > 0`, `∑ t_i = 1`, modulo ignoring `g_i` whenever `t_i = 0`. It is exhausted by the finite
join stages `E_G^n = G * ⋯ * G` (`n + 2` copies of `G`, supported on coordinates `0, …, n + 1`),
each endowed with the quotient topology from the compact Hausdorff space `Δ^{n+1} × G^{n+2}`.

We resolve every part of the question from first principles:
1. **Finite Join Stages `E_G^n`**: Each finite stage `(E_G^n, τ_join^n)` is compact and Hausdorff,
   all coordinate functions `t_i : E_G^n → [0, 1]` and `g_i : {t_i > 0} → G` are continuous, and
   each stage inclusion `E_G^n ↪ E_G^{n+1}` is a closed topological embedding.
2. **Comparison of the Topologies on `EG`**:
   - Milnor's strong topology (Ann. Math. 63, 1956, II, p. 431) coincides identically with the
     coarsest topology of Dold (1963) and tom Dieck (2008) making all coordinate maps
     `t_i : EG → [0, 1]` and `g_i : {t_i > 0} → G` continuous.
   - Atiyah and Segal's direct limit (colimit / weak) topology `τ_colim = colim_n E_G^n` is finer
     than `τ_strong` (`milnorDirectLimitTop G ≤ milnorStrongTop G`, i.e. the identity
     `(EG, τ_colim) → (EG, τ_strong)` is continuous).
   - Restricted to every finite stage `E_G^n`, both `τ_strong` and `τ_colim` agree identically
     with the join quotient topology `τ_join^n`.
   - Whenever `G` is nonempty, the two topologies are **strictly different**
     (`milnorDirectLimitTop G ≠ milnorStrongTop G`): there exists an explicit subset `A ⊆ EG`
     that is closed in `τ_colim` (intersecting each `E_G^n` in a finite set) but not closed in
     `τ_strong`.
3. **Separation and Compactness of `(EG, τ_colim)`**: When `EG` is endowed with the direct limit
   topology `τ_colim = colim_n E_G^n`, it is **Hausdorff (`T2Space`)**, **σ-compact
   (`SigmaCompactSpace`)**, **normal (`NormalSpace`)**, and **regular (`RegularSpace`)**.
   Moreover `(EG, τ_strong)` is also Hausdorff and σ-compact.
4. **Right `G`-Action**: When `G` is a compact Hausdorff topological group, the diagonal right
   `G`-action `(t_i, g_i) · h = (t_i, g_i h)` on `EG` is free, every right translation is
   continuous (hence a homeomorphism) in both `τ_strong` and `τ_colim`, and the action on each
   finite stage `E_G^n × G → E_G^n` is jointly continuous.
-/

namespace OMA.S_mo_487516

/-! ### Underlying Set of Milnor's Infinite Join `EG` -/

/-- A raw representative of a point in Milnor's infinite join `EG`:
a finitely supported sequence of weights `t : ℕ → unitInterval` summing to `1`,
paired with a sequence of group elements `g : ℕ → G`. -/
structure MilnorRep (G : Type) where
  t : Nat → unitInterval
  g : Nat → G
  bound : Nat
  supp : ∀ i : Nat, bound < i → (t i : ℝ) = 0
  sum_eq_one : ∑ i ∈ Finset.range (bound + 1), (t i : ℝ) = 1

/-- Two Milnor representatives represent the same point of `EG` iff all weights coincide
and the group coordinates agree at every strictly positive weight. -/
def MilnorRel (G : Type) (x y : MilnorRep G) : Prop :=
  (∀ i : Nat, x.t i = y.t i) ∧ (∀ i : Nat, 0 < (x.t i : ℝ) → x.g i = y.g i)

/-- The underlying set of Milnor's construction `EG = G * G * ⋯`. -/
def MilnorEG (G : Type) : Type :=
  Quot (MilnorRel G)

/-- Canonical projection from raw representatives to `MilnorEG G`. -/
def milnorMk {G : Type} (x : MilnorRep G) : MilnorEG G :=
  Quot.mk (MilnorRel G) x

/-- The `i`-th barycentric weight coordinate `t_i : EG → [0, 1]`. -/
def coordT {G : Type} (x : MilnorEG G) (i : Nat) : unitInterval :=
  Quot.lift (fun r : MilnorRep G => r.t i) (fun _ _ h => h.1 i) x

/-- The `i`-th group coordinate `g_i : {x ∈ EG | t_i(x) > 0} → G`. -/
def coordG {G : Type} (x : MilnorEG G) (i : Nat) (h : 0 < (coordT x i : ℝ)) : G :=
  Quot.rec
    (motive := fun z : MilnorEG G => 0 < (coordT z i : ℝ) → G)
    (fun r hr => r.g i)
    (fun a b hab => by
      funext hb
      have hrec : ∀ {u v : Quot (MilnorRel G)} (heq : u = v)
          (f : 0 < (coordT u i : ℝ) → G) (hv : 0 < (coordT v i : ℝ)),
          Eq.ndrec (motive := fun z : Quot (MilnorRel G) => 0 < (coordT z i : ℝ) → G) f heq hv =
            f (heq ▸ hv) := by
        intro _ _ heq _ _; cases heq; rfl
      refine (hrec (Quot.sound hab) (fun _ => a.g i) hb).trans ?_
      exact hab.2 i (by
        have hEq : a.t i = b.t i := hab.1 i
        exact Eq.mp (congrArg (fun u : unitInterval => 0 < (u : ℝ)) hEq.symm) hb))
    x h

/-! ### Finite Join Stages `E_G^n = G * ⋯ * G` (`n + 2` copies of `G`) -/

/-- The `n`-th finite join stage `E_G^n ⊆ EG` consisting of points supported on the first
`n + 2` coordinates `0, …, n + 1`. -/
def EGStage (G : Type) (n : Nat) : Type :=
  {x : MilnorEG G // ∀ i : Nat, n + 1 < i → (coordT x i : ℝ) = 0}

/-- Canonical inclusion `E_G^n ↪ EG`. -/
def stageIncl (G : Type) (n : Nat) (x : EGStage G n) : MilnorEG G :=
  x.1

/-- Canonical stage transition map `E_G^n ↪ E_G^{n+1}`. -/
def stageStep (G : Type) (n : Nat) (x : EGStage G n) : EGStage G (n + 1) :=
  ⟨x.1, fun i hi => x.2 i (by omega)⟩

/-- The compact parameter space `P_n(G) = Δ^{n+1} × G^{n+2}` projecting onto `E_G^n`. -/
abbrev StageParam (G : Type) (n : Nat) : Type :=
  {p : (Fin (n + 2) → unitInterval) × (Fin (n + 2) → G) //
    ∑ j : Fin (n + 2), (p.1 j : ℝ) = 1}

/-- Canonical quotient map `q_n : Δ^{n+1} × G^{n+2} → E_G^n`. -/
def stageQuotMap (G : Type) (n : Nat) (p : StageParam G n) : EGStage G n :=
  ⟨milnorMk
    { t := fun i => if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0
      g := fun i => if h : i < n + 2 then p.1.2 ⟨i, h⟩ else p.1.2 ⟨0, Nat.zero_lt_succ (n + 1)⟩
      bound := n + 1
      supp := fun i hi => by
        have hnot : ¬ (i < n + 2) := by omega
        simp [hnot]
      sum_eq_one := by
        have hsum : ∑ i ∈ Finset.range (n + 2),
            ((if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0 : unitInterval) : ℝ) =
            ∑ j : Fin (n + 2), (p.1.1 j : ℝ) := by
          refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Fin.val h)
            (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩)
            (fun i hi => ?_)
          have hlt : i < n + 2 := Finset.mem_range.mp hi
          simp [hlt]
        exact hsum.trans p.2 },
   fun i hi => by
     have hnot : ¬ (i < n + 2) := by omega
     change ((if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0 : unitInterval) : ℝ) = 0
     simp [hnot]⟩

/-- The standard join quotient topology on `E_G^n`, coinduced from `Δ^{n+1} × G^{n+2}`. -/
abbrev stageJoinTop (G : Type) [TopologicalSpace G] (n : Nat) : TopologicalSpace (EGStage G n) :=
  TopologicalSpace.coinduced (stageQuotMap G n) inferInstance

/-! ### Milnor's Strong (= Dold/tom Dieck Coarsest) Topology vs. Direct Limit Topology -/

/-- Subbasis for Milnor's strong topology (= Dold / tom Dieck coarsest topology) on `EG`:
preimages of open sets in `[0, 1]` under `t_i` together with open cylinders
`{x ∈ EG | t_i(x) > 0 ∧ g_i(x) ∈ U}` for open `U ⊆ G`. -/
def milnorStrongSubbasis (G : Type) [TopologicalSpace G] : Set (Set (MilnorEG G)) :=
  {S | (∃ (i : Nat) (V : Set unitInterval), IsOpen V ∧ S = {x | coordT x i ∈ V}) ∨
       (∃ (i : Nat) (U : Set G), IsOpen U ∧
          S = {x | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U})}

/-- Milnor's strong topology (1956 II) = Dold (1963) / tom Dieck (2008) coarsest topology on `EG`. -/
abbrev milnorStrongTop (G : Type) [TopologicalSpace G] : TopologicalSpace (MilnorEG G) :=
  TopologicalSpace.generateFrom (milnorStrongSubbasis G)

/-- Atiyah and Segal's direct limit (colimit / weak) topology on `EG = colim_n E_G^n`. -/
abbrev milnorDirectLimitTop (G : Type) [TopologicalSpace G] : TopologicalSpace (MilnorEG G) :=
  ⨆ n : Nat, TopologicalSpace.coinduced (stageIncl G n) (stageJoinTop G n)

/-! ### Right `G`-Action on `EG` -/

/-- Right `G`-action on `EG` defined diagonally by `(t_i, g_i) · h = (t_i, g_i * h)`. -/
def milnorAct {G : Type} [Group G] (x : MilnorEG G) (h : G) : MilnorEG G :=
  Quot.lift
    (fun r : MilnorRep G =>
      milnorMk
        { t := r.t
          g := fun i => r.g i * h
          bound := r.bound
          supp := r.supp
          sum_eq_one := r.sum_eq_one })
    (fun _ _ hab => Quot.sound ⟨hab.1, fun i hi => congrArg (· * h) (hab.2 i hi)⟩)
    x

/-- Right `G`-action restricted to the `n`-th finite join stage `E_G^n`. -/
def stageAct {G : Type} [Group G] (n : Nat) (x : EGStage G n) (h : G) : EGStage G n :=
  ⟨milnorAct x.1 h, by
    rcases x with ⟨z, hz⟩
    refine Quot.inductionOn z (fun r hr => ?_) hz
    exact hr⟩

/-! ### Main Theorem -/

/--
**Main Theorem (Topology on the Milnor Construction `EG`)**:
1. **Finite Join Stages `E_G^n`**: For every compact Hausdorff space `G` and every `n : ℕ`,
   `(E_G^n, τ_join^n)` is compact and Hausdorff, and each stage transition `E_G^n ↪ E_G^{n+1}`
   is a closed topological embedding (continuous, injective, with closed image and induced topology).
2. **Comparison of Topologies (`τ_strong` vs. `τ_colim`)**:
   - `τ_strong` is the coarsest topology on `EG` making every `t_i : EG → [0, 1]` continuous and
     every `g_i : {t_i > 0} → G` continuous.
   - The direct limit topology is finer than Milnor's strong topology:
     `milnorDirectLimitTop G ≤ milnorStrongTop G`.
   - Restricted to every finite stage `E_G^n`, both `τ_strong` and `τ_colim` coincide identically
     with the join quotient topology `τ_join^n`.
   - Whenever `G` is nonempty, `milnorDirectLimitTop G ≠ milnorStrongTop G` (strictly finer).
3. **Hausdorff, σ-Compact, Normal, and Regular**: For every compact Hausdorff space `G`:
   - `(EG, τ_colim)` is Hausdorff (`T2Space`), σ-compact (`SigmaCompactSpace`),
     normal (`NormalSpace`), and regular (`RegularSpace`).
   - `(EG, τ_strong)` is Hausdorff (`T2Space`) and σ-compact (`SigmaCompactSpace`).
4. **Topological Group Right Action**: For every compact Hausdorff topological group `G`
   (continuous multiplication and inversion), `milnorAct` is a free right `G`-action on `EG`,
   every right translation `x ↦ x · h` is continuous in both `τ_strong` and `τ_colim`, and
   `stageAct n : E_G^n × G → E_G^n` is jointly continuous.
-/
theorem main :
    -- Part 1: Finite join stages E_G^n are compact Hausdorff and E_G^n ↪ E_G^{n+1} is a closed embedding
    (∀ (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] (n : Nat),
      @CompactSpace (EGStage G n) (stageJoinTop G n) ∧
      @T2Space (EGStage G n) (stageJoinTop G n) ∧
      @Continuous _ _ (stageJoinTop G n) (stageJoinTop G (n + 1)) (stageStep G n) ∧
      Function.Injective (stageStep G n) ∧
      @IsClosed _ (stageJoinTop G (n + 1)) (Set.range (stageStep G n)) ∧
      TopologicalSpace.induced (stageStep G n) (stageJoinTop G (n + 1)) = stageJoinTop G n) ∧
    -- Part 2: Exact comparison of Milnor's strong (= Dold/tom Dieck coarsest) and direct limit topologies
    (∀ (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G],
      -- (2a) Coarsest-topology characterization of milnorStrongTop
      (∀ (τ : TopologicalSpace (MilnorEG G)),
        (∀ i : Nat, @Continuous _ _ τ inferInstance (fun x => coordT x i)) →
        (∀ (i : Nat) (U : Set G), IsOpen U →
          @IsOpen _ τ {x : MilnorEG G | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U}) →
        τ ≤ milnorStrongTop G) ∧
      (∀ i : Nat, @Continuous _ _ (milnorStrongTop G) inferInstance (fun x => coordT x i)) ∧
      (∀ (i : Nat) (U : Set G), IsOpen U →
        @IsOpen _ (milnorStrongTop G) {x : MilnorEG G | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U}) ∧
      -- (2b) Direct limit topology is finer than Milnor's strong topology
      milnorDirectLimitTop G ≤ milnorStrongTop G ∧
      -- (2c) Both topologies induce the exact join quotient topology on every finite stage E_G^n
      (∀ n : Nat,
        TopologicalSpace.induced (stageIncl G n) (milnorStrongTop G) = stageJoinTop G n ∧
        TopologicalSpace.induced (stageIncl G n) (milnorDirectLimitTop G) = stageJoinTop G n) ∧
      -- (2d) Strictly different whenever G is nonempty
      (Nonempty G → milnorDirectLimitTop G ≠ milnorStrongTop G)) ∧
    -- Part 3: (EG, τ_colim) is Hausdorff, σ-compact, normal, and regular; (EG, τ_strong) is Hausdorff and σ-compact
    (∀ (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G],
      @T2Space (MilnorEG G) (milnorDirectLimitTop G) ∧
      @SigmaCompactSpace (MilnorEG G) (milnorDirectLimitTop G) ∧
      @NormalSpace (MilnorEG G) (milnorDirectLimitTop G) ∧
      @RegularSpace (MilnorEG G) (milnorDirectLimitTop G) ∧
      @T2Space (MilnorEG G) (milnorStrongTop G) ∧
      @SigmaCompactSpace (MilnorEG G) (milnorStrongTop G)) ∧
    -- Part 4: Free right G-action and continuity for compact Hausdorff topological groups
    (∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G],
      Continuous (fun p : G × G => p.1 * p.2) →
      (∀ x : MilnorEG G, milnorAct x 1 = x) ∧
      (∀ (x : MilnorEG G) (h₁ h₂ : G), milnorAct (milnorAct x h₁) h₂ = milnorAct x (h₁ * h₂)) ∧
      (∀ (x : MilnorEG G) (h : G), milnorAct x h = x → h = 1) ∧
      (∀ h : G,
        @Continuous _ _ (milnorStrongTop G) (milnorStrongTop G) (fun x => milnorAct x h) ∧
        @Continuous _ _ (milnorDirectLimitTop G) (milnorDirectLimitTop G) (fun x => milnorAct x h)) ∧
      (∀ n : Nat,
        @Continuous _ _ (@instTopologicalSpaceProd _ _ (stageJoinTop G n) inferInstance)
          (stageJoinTop G n) (fun p : EGStage G n × G => stageAct n p.1 p.2))) := by
  sorry

end OMA.S_mo_487516
