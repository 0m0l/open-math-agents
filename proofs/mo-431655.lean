import OMAStatements.S_mo_431655


namespace OMA.S_mo_431655
namespace D226

/-- A crude bound on the de Bruijn indices occurring free in a formula. -/
def fvb : SetForm → Nat
  | .eq i j => i + j + 1
  | .mem i j => i + j + 1
  | .bot => 0
  | .imp φ ψ => fvb φ + fvb ψ
  | .bAll k φ => k + 1 + fvb φ
  | .bEx k φ => k + 1 + fvb φ
  | .all φ => fvb φ
  | .ex φ => fvb φ

theorem ext_agree {α : Type} (ρ ρ' : Nat → α) (x : α) (N : Nat)
    (h : ∀ k, k < N → ρ k = ρ' k) :
    ∀ k, k < N + 1 → extendEnv ρ x k = extendEnv ρ' x k
  | 0, _ => rfl
  | k + 1, hk => h k (by omega)

theorem satFull_agree (H : CumHierarchy) :
    ∀ (φ : SetForm) (ρ ρ' : Nat → H.Univ), (∀ k, k < fvb φ → ρ k = ρ' k) →
      (SatFull H ρ φ ↔ SatFull H ρ' φ)
  | .eq i j, ρ, ρ', h => by
      simp only [SatFull]
      rw [h i (by simp only [fvb]; omega), h j (by simp only [fvb]; omega)]
  | .mem i j, ρ, ρ', h => by
      simp only [SatFull]
      rw [h i (by simp only [fvb]; omega), h j (by simp only [fvb]; omega)]
  | .bot, ρ, ρ', h => Iff.rfl
  | .imp φ ψ, ρ, ρ', h => by
      simp only [SatFull]
      rw [satFull_agree H φ ρ ρ' (fun k hk => h k (by simp only [fvb]; omega)),
        satFull_agree H ψ ρ ρ' (fun k hk => h k (by simp only [fvb]; omega))]
  | .bAll k φ, ρ, ρ', h => by
      simp only [SatFull]
      rw [h k (by simp only [fvb]; omega)]
      exact ⟨fun H1 x hx => (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 (H1 x hx),
        fun H1 x hx => (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 (H1 x hx)⟩
  | .bEx k φ, ρ, ρ', h => by
      simp only [SatFull]
      rw [h k (by simp only [fvb]; omega)]
      exact ⟨fun ⟨x, hx, H1⟩ => ⟨x, hx, (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 H1⟩,
        fun ⟨x, hx, H1⟩ => ⟨x, hx, (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 H1⟩⟩
  | .all φ, ρ, ρ', h => by
      simp only [SatFull]
      exact ⟨fun H1 x => (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 (H1 x),
        fun H1 x => (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 (H1 x)⟩
  | .ex φ, ρ, ρ', h => by
      simp only [SatFull]
      exact ⟨fun ⟨x, H1⟩ => ⟨x, (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 H1⟩,
        fun ⟨x, H1⟩ => ⟨x, (satFull_agree H φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 H1⟩⟩

theorem satStage_agree (H : CumHierarchy) (β : H.Idx) :
    ∀ (φ : SetForm) (ρ ρ' : Nat → H.Univ), (∀ k, k < fvb φ → ρ k = ρ' k) →
      (SatStage H β ρ φ ↔ SatStage H β ρ' φ)
  | .eq i j, ρ, ρ', h => by
      simp only [SatStage]
      rw [h i (by simp only [fvb]; omega), h j (by simp only [fvb]; omega)]
  | .mem i j, ρ, ρ', h => by
      simp only [SatStage]
      rw [h i (by simp only [fvb]; omega), h j (by simp only [fvb]; omega)]
  | .bot, ρ, ρ', h => Iff.rfl
  | .imp φ ψ, ρ, ρ', h => by
      simp only [SatStage]
      rw [satStage_agree H β φ ρ ρ' (fun k hk => h k (by simp only [fvb]; omega)),
        satStage_agree H β ψ ρ ρ' (fun k hk => h k (by simp only [fvb]; omega))]
  | .bAll k φ, ρ, ρ', h => by
      simp only [SatStage]
      rw [h k (by simp only [fvb]; omega)]
      exact ⟨fun H1 x hs hx => (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 (H1 x hs hx),
        fun H1 x hs hx => (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 (H1 x hs hx)⟩
  | .bEx k φ, ρ, ρ', h => by
      simp only [SatStage]
      rw [h k (by simp only [fvb]; omega)]
      exact ⟨fun ⟨x, hs, hx, H1⟩ => ⟨x, hs, hx, (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 H1⟩,
        fun ⟨x, hs, hx, H1⟩ => ⟨x, hs, hx, (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 H1⟩⟩
  | .all φ, ρ, ρ', h => by
      simp only [SatStage]
      exact ⟨fun H1 x hs => (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 (H1 x hs),
        fun H1 x hs => (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 (H1 x hs)⟩
  | .ex φ, ρ, ρ', h => by
      simp only [SatStage]
      exact ⟨fun ⟨x, hs, H1⟩ => ⟨x, hs, (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).1 H1⟩,
        fun ⟨x, hs, H1⟩ => ⟨x, hs, (satStage_agree H β φ _ _ (fun j hj =>
          ext_agree ρ ρ' x (fvb φ) (fun i hi => h i (by simp only [fvb]; omega)) j (by omega))).2 H1⟩⟩

theorem envInStage_ext (H : CumHierarchy) (β : H.Idx) (ρ : Nat → H.Univ) (x : H.Univ)
    (hρ : EnvInStage H β ρ) (hx : H.stage β x) : EnvInStage H β (extendEnv ρ x)
  | 0 => hx
  | k + 1 => hρ k

/-- Δ₀ formulas are absolute between a stage and the full universe. -/
theorem delta0_abs (H : CumHierarchy) (β : H.Idx) :
    ∀ (φ : SetForm), IsDelta0 φ → ∀ (ρ : Nat → H.Univ), EnvInStage H β ρ →
      (SatStage H β ρ φ ↔ SatFull H ρ φ)
  | .eq i j, _, ρ, _ => Iff.rfl
  | .mem i j, _, ρ, _ => Iff.rfl
  | .bot, _, ρ, _ => Iff.rfl
  | .imp φ ψ, hd, ρ, hρ => by
      simp only [SatStage, SatFull]
      rw [delta0_abs H β φ hd.1 ρ hρ, delta0_abs H β ψ hd.2 ρ hρ]
  | .bAll k φ, hd, ρ, hρ => by
      simp only [SatStage, SatFull]
      constructor
      · intro H1 x hx
        have hs : H.stage β x := H.trans_stage β x (ρ k) hx (hρ k)
        exact (delta0_abs H β φ hd _ (envInStage_ext H β ρ x hρ hs)).1 (H1 x hs hx)
      · intro H1 x hs hx
        exact (delta0_abs H β φ hd _ (envInStage_ext H β ρ x hρ hs)).2 (H1 x hx)
  | .bEx k φ, hd, ρ, hρ => by
      simp only [SatStage, SatFull]
      constructor
      · intro ⟨x, hs, hx, H1⟩
        exact ⟨x, hx, (delta0_abs H β φ hd _ (envInStage_ext H β ρ x hρ hs)).1 H1⟩
      · intro ⟨x, hx, H1⟩
        have hs : H.stage β x := H.trans_stage β x (ρ k) hx (hρ k)
        exact ⟨x, hs, hx, (delta0_abs H β φ hd _ (envInStage_ext H β ρ x hρ hs)).2 H1⟩
  | .all φ, hd, _, _ => hd.elim
  | .ex φ, hd, _, _ => hd.elim

/-- Level-0 Σ/Π formulas are Δ₀. -/
theorem level0_delta0 :
    ∀ (φ : SetForm), (∀ n, IsSigma n φ → n = 0 → IsDelta0 φ) ∧ (∀ n, IsPi n φ → n = 0 → IsDelta0 φ)
  | .eq i j => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | .mem i j => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | .bot => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | .imp φ ψ => by
      refine ⟨fun n h hn => ?_, fun n h hn => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd
        | of_pi _ => omega
        | imp h1 h2 => exact ⟨(level0_delta0 φ).2 n h1 hn, (level0_delta0 ψ).1 n h2 hn⟩
      · cases h with
        | of_delta0 hd => exact hd
        | of_sigma _ => omega
        | imp h1 h2 => exact ⟨(level0_delta0 φ).1 n h1 hn, (level0_delta0 ψ).2 n h2 hn⟩
  | .bAll k φ => by
      refine ⟨fun n h hn => ?_, fun n h hn => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd
        | of_pi _ => omega
        | bAll h1 => exact (level0_delta0 φ).1 n h1 hn
      · cases h with
        | of_delta0 hd => exact hd
        | of_sigma _ => omega
        | bAll h1 => exact (level0_delta0 φ).2 n h1 hn
  | .bEx k φ => by
      refine ⟨fun n h hn => ?_, fun n h hn => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd
        | of_pi _ => omega
        | bEx h1 => exact (level0_delta0 φ).1 n h1 hn
      · cases h with
        | of_delta0 hd => exact hd
        | of_sigma _ => omega
        | bEx h1 => exact (level0_delta0 φ).2 n h1 hn
  | .all φ => by
      refine ⟨fun n h hn => ?_, fun n h hn => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd
        | of_pi _ => omega
      · cases h with
        | of_delta0 hd => exact hd
        | of_sigma _ => omega
        | all _ => omega
  | .ex φ => by
      refine ⟨fun n h hn => ?_, fun n h hn => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd
        | of_pi _ => omega
        | ex _ => omega
      · cases h with
        | of_delta0 hd => exact hd
        | of_sigma _ => omega

theorem sigmaElem0 (H : CumHierarchy) (β : H.Idx) : SigmaElemStage 0 H β :=
  fun φ ρ h hρ => delta0_abs H β φ ((level0_delta0 φ).1 0 h rfl) ρ hρ

end D226
end OMA.S_mo_431655


namespace OMA.S_mo_431655
namespace D226

/-- Under `Σ_n`-elementarity, `Π_n` formulas are absolute too (via negation). -/
theorem pi_abs (H : CumHierarchy) (β : H.Idx) (n : Nat) (hel : SigmaElemStage n H β)
    (φ : SetForm) (hp : IsPi n φ) (ρ : Nat → H.Univ) (hρ : EnvInStage H β ρ) :
    SatStage H β ρ φ ↔ SatFull H ρ φ := by
  have hneg := hel (.imp φ .bot) ρ (IsSigma.imp hp (IsSigma.of_delta0 trivial)) hρ
  simp only [SatStage, SatFull] at hneg
  constructor
  · intro h1
    exact Classical.byContradiction fun h2 => hneg.2 h2 h1
  · intro h1
    exact Classical.byContradiction fun h2 => hneg.1 h2 h1

/-- Part (1b): `Σ_n`-elementarity gives upward `Σ_{n+1}` and downward `Π_{n+1}` absoluteness. -/
theorem updown (H : CumHierarchy) (β : H.Idx) (n : Nat) (hel : SigmaElemStage n H β) :
    ∀ (φ : SetForm) (ρ : Nat → H.Univ), EnvInStage H β ρ →
      (IsSigma (n + 1) φ → SatStage H β ρ φ → SatFull H ρ φ) ∧
      (IsPi (n + 1) φ → SatFull H ρ φ → SatStage H β ρ φ)
  | .eq i j, ρ, hρ => ⟨fun _ h => h, fun _ h => h⟩
  | .mem i j, ρ, hρ => ⟨fun _ h => h, fun _ h => h⟩
  | .bot, ρ, hρ => ⟨fun _ h => h, fun _ h => h⟩
  | .imp φ ψ, ρ, hρ => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1
        | of_pi hp => exact (pi_abs H β n hel _ hp ρ hρ).1
        | imp h1 h2 =>
          intro hs hf
          exact (updown H β n hel ψ ρ hρ).1 h2 (hs ((updown H β n hel φ ρ hρ).2 h1 hf))
      · cases h with
        | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2
        | of_sigma hs => exact (hel _ ρ hs hρ).2
        | imp h1 h2 =>
          intro hf hs
          exact (updown H β n hel ψ ρ hρ).2 h2 (hf ((updown H β n hel φ ρ hρ).1 h1 hs))
  | .bAll k φ, ρ, hρ => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1
        | of_pi hp => exact (pi_abs H β n hel _ hp ρ hρ).1
        | bAll h1 =>
          intro hs x hx
          have hxs : H.stage β x := H.trans_stage β x (ρ k) hx (hρ k)
          exact (updown H β n hel φ _ (envInStage_ext H β ρ x hρ hxs)).1 h1 (hs x hxs hx)
      · cases h with
        | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2
        | of_sigma hs => exact (hel _ ρ hs hρ).2
        | bAll h1 =>
          intro hf x hxs hx
          exact (updown H β n hel φ _ (envInStage_ext H β ρ x hρ hxs)).2 h1 (hf x hx)
  | .bEx k φ, ρ, hρ => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).1
        | of_pi hp => exact (pi_abs H β n hel _ hp ρ hρ).1
        | bEx h1 =>
          intro ⟨x, hxs, hx, hs⟩
          exact ⟨x, hx, (updown H β n hel φ _ (envInStage_ext H β ρ x hρ hxs)).1 h1 hs⟩
      · cases h with
        | of_delta0 hd => exact (delta0_abs H β _ hd ρ hρ).2
        | of_sigma hs => exact (hel _ ρ hs hρ).2
        | bEx h1 =>
          intro ⟨x, hx, hf⟩
          have hxs : H.stage β x := H.trans_stage β x (ρ k) hx (hρ k)
          exact ⟨x, hxs, hx, (updown H β n hel φ _ (envInStage_ext H β ρ x hρ hxs)).2 h1 hf⟩
  | .all φ, ρ, hρ => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd.elim
        | of_pi hp => exact (pi_abs H β n hel _ hp ρ hρ).1
      · cases h with
        | of_delta0 hd => exact hd.elim
        | of_sigma hs => exact (hel _ ρ hs hρ).2
        | all h1 =>
          intro hf x hxs
          exact (updown H β n hel φ _ (envInStage_ext H β ρ x hρ hxs)).2 h1 (hf x)
  | .ex φ, ρ, hρ => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | of_delta0 hd => exact hd.elim
        | of_pi hp => exact (pi_abs H β n hel _ hp ρ hρ).1
        | ex h1 =>
          intro ⟨x, hxs, hs⟩
          exact ⟨x, (updown H β n hel φ _ (envInStage_ext H β ρ x hρ hxs)).1 h1 hs⟩
      · cases h with
        | of_delta0 hd => exact hd.elim
        | of_sigma hs => exact (hel _ ρ hs hρ).2

theorem part1 (H : CumHierarchy) (β : H.Idx) (n : Nat) :
      SigmaElemStage 0 H β ∧
      (SigmaElemStage n H β →
        (∀ φ ρ, IsSigma (n + 1) φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) ∧
        (∀ φ ρ, IsPi (n + 1) φ → EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ)) ∧
      (SigmaElemStage 1 H β ↔
        ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) := by
  refine ⟨sigmaElem0 H β, fun hel => ⟨fun φ ρ hs hρ => (updown H β n hel φ ρ hρ).1 hs,
    fun φ ρ hp hρ => (updown H β n hel φ ρ hρ).2 hp⟩, ⟨fun hel φ ρ hp hρ => ?_, fun hup => ?_⟩⟩
  · exact (pi_abs H β 1 hel φ hp ρ hρ).1
  · intro φ ρ hs hρ
    refine ⟨(updown H β 0 (sigmaElem0 H β) φ ρ hρ).1 hs, fun hf => ?_⟩
    have h2 := hup (.imp φ .bot) ρ (IsPi.imp hs (IsPi.of_delta0 trivial)) hρ
    simp only [SatStage, SatFull] at h2
    exact Classical.byContradiction fun hn => h2 hn hf

/-- Environment with the parameter `a` placed at index `M`. -/
def putAt {α : Type} (ρ : Nat → α) (M : Nat) (a : α) : Nat → α :=
  fun k => if k = M then a else ρ k

theorem putAt_agree {α : Type} (ρ : Nat → α) (M : Nat) (a x y : α) :
    ∀ k, k < M + 2 → extendEnv (extendEnv (putAt ρ M a) x) y k = extendEnv (extendEnv ρ x) y k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => by
      show putAt ρ M a k = ρ k
      unfold putAt
      rw [if_neg (by omega)]

theorem bounded_put (H : CumHierarchy) (ρ : Nat → H.Univ) (M : Nat) (a : H.Univ)
    (hb : BoundedEnv H ρ) : BoundedEnv H (putAt ρ M a) := by
  obtain ⟨β1, h1⟩ := hb
  obtain ⟨β2, h2⟩ := H.covering a
  obtain ⟨β, hβ⟩ := H.directed β1 β2
  refine ⟨β, fun k => ?_⟩
  unfold putAt
  by_cases hk : k = M
  · rw [if_pos hk]; exact hβ a (Or.inr h2)
  · rw [if_neg hk]; exact hβ (ρ k) (Or.inl (h1 k))

/-- Core collection argument: if the collection formula reflects to a stage with upward
absoluteness for `φ`, the stage collects witnesses. -/
theorem collect_core (H : CumHierarchy) (m : Nat) (φ : SetForm) (ρ : Nat → H.Univ) (a : H.Univ)
    (hs : IsSigma (m + 1) φ) (hb : BoundedEnv H ρ)
    (htot : ∀ x : H.Univ, H.mem x a → ∃ y : H.Univ, SatFull H (extendEnv (extendEnv ρ x) y) φ)
    (hrefl : ∀ (ψ : SetForm) (σ : Nat → H.Univ), IsPi (m + 2) ψ → BoundedEnv H σ → SatFull H σ ψ →
      ∃ β : H.Idx, EnvInStage H β σ ∧ SigmaElemStage m H β ∧ SatStage H β σ ψ) :
    ∃ β : H.Idx, ∀ x : H.Univ, H.mem x a →
      ∃ y : H.Univ, H.stage β y ∧ SatFull H (extendEnv (extendEnv ρ x) y) φ := by
  let M := fvb φ
  let σ := putAt ρ M a
  have hag : ∀ x y, (SatFull H (extendEnv (extendEnv σ x) y) φ ↔
      SatFull H (extendEnv (extendEnv ρ x) y) φ) := fun x y =>
    satFull_agree H φ _ _ (fun k hk => putAt_agree ρ M a x y k (by omega))
  have hσM : σ M = a := by show putAt ρ M a M = a; unfold putAt; rw [if_pos rfl]
  have hψ : IsPi (m + 2) (.bAll M (.ex φ)) := IsPi.of_sigma (IsSigma.bAll (IsSigma.ex hs))
  have hsat : SatFull H σ (.bAll M (.ex φ)) := by
    simp only [SatFull]
    intro x hx
    rw [hσM] at hx
    obtain ⟨y, hy⟩ := htot x hx
    exact ⟨y, (hag x y).2 hy⟩
  obtain ⟨β, hσ, hel, hst⟩ := hrefl _ σ hψ (bounded_put H ρ M a hb) hsat
  refine ⟨β, fun x hx => ?_⟩
  have hx' : H.mem x (σ M) := by rw [hσM]; exact hx
  have hxs : H.stage β x := H.trans_stage β x (σ M) hx' (hσ M)
  simp only [SatStage] at hst
  obtain ⟨y, hys, hy⟩ := hst x hxs hx'
  refine ⟨y, hys, (hag x y).1 ?_⟩
  exact (updown H β m hel φ _ (envInStage_ext H β _ y (envInStage_ext H β σ x hσ hxs) hys)).1 hs hy

theorem admiss_of_collect (H : CumHierarchy) (m : Nat) (hc : SigmaCollection m H) :
    SigmaAdmissible m H := by
  intro φ ρ a hs hb htot
  obtain ⟨β, hβ⟩ := hc φ ρ a hs hb (fun x hx => (htot x hx).elim fun y hy => ⟨y, hy.1⟩)
  refine ⟨β, fun x y hx hy => ?_⟩
  obtain ⟨y', hy's, hy'⟩ := hβ x hx
  obtain ⟨z, _, hz⟩ := htot x hx
  have e1 := hz y hy
  have e2 := hz y' hy'
  rw [e1, ← e2]
  exact hy's

theorem part2 (n : Nat) (H : CumHierarchy) (h : SigmaElemPiReflecting n (n + 2) H) :
    SigmaCollection (n + 1) H ∧ SigmaAdmissible (n + 1) H := by
  have hc : SigmaCollection (n + 1) H := fun φ ρ a hs hb htot =>
    collect_core H n φ ρ a hs hb htot h
  exact ⟨hc, admiss_of_collect H _ hc⟩

theorem part3 (H : CumHierarchy) (h : PiReflecting 2 H) :
    SigmaCollection 1 H ∧ SigmaAdmissible 1 H := by
  have hc : SigmaCollection 1 H := fun φ ρ a hs hb htot =>
    collect_core H 0 φ ρ a hs hb htot (fun ψ σ hp hb hf => by
      obtain ⟨β, h1, h2⟩ := h ψ σ hp hb hf
      exact ⟨β, h1, sigmaElem0 H β, h2⟩)
  exact ⟨hc, admiss_of_collect H _ hc⟩

end D226
end OMA.S_mo_431655


namespace OMA.S_mo_431655
namespace D226

/-- Satisfaction is invariant under an isomorphism of the universe onto a stage. -/
theorem iso_sat (H : CumHierarchy) (β : H.Idx) (f : H.Univ → H.Univ)
    (hst : ∀ u, H.stage β (f u)) (hsurj : ∀ v, H.stage β v → ∃ u, f u = v)
    (hinj : ∀ u v, f u = f v → u = v) (hmem : ∀ u v, H.mem (f u) (f v) ↔ H.mem u v) :
    ∀ (φ : SetForm) (ρ : Nat → H.Univ), SatStage H β (fun k => f (ρ k)) φ ↔ SatFull H ρ φ
  | .eq i j, ρ => ⟨fun h => hinj _ _ h, fun h => by show f (ρ i) = f (ρ j); rw [h]⟩
  | .mem i j, ρ => hmem (ρ i) (ρ j)
  | .bot, ρ => Iff.rfl
  | .imp φ ψ, ρ => by
      simp only [SatStage, SatFull]
      rw [iso_sat H β f hst hsurj hinj hmem φ ρ, iso_sat H β f hst hsurj hinj hmem ψ ρ]
  | .bAll k φ, ρ => by
      simp only [SatStage, SatFull]
      constructor
      · intro h1 x hx
        have := h1 (f x) (hst x) ((hmem x (ρ k)).2 hx)
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl] at this
        exact (iso_sat H β f hst hsurj hinj hmem φ _).1 this
      · intro h1 y hy hm
        obtain ⟨x, rfl⟩ := hsurj y hy
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl]
        exact (iso_sat H β f hst hsurj hinj hmem φ _).2 (h1 x ((hmem x (ρ k)).1 hm))
  | .bEx k φ, ρ => by
      simp only [SatStage, SatFull]
      constructor
      · intro ⟨y, hy, hm, h1⟩
        obtain ⟨x, rfl⟩ := hsurj y hy
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl] at h1
        exact ⟨x, (hmem x (ρ k)).1 hm, (iso_sat H β f hst hsurj hinj hmem φ _).1 h1⟩
      · intro ⟨x, hx, h1⟩
        refine ⟨f x, hst x, (hmem x (ρ k)).2 hx, ?_⟩
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl]
        exact (iso_sat H β f hst hsurj hinj hmem φ _).2 h1
  | .all φ, ρ => by
      simp only [SatStage, SatFull]
      constructor
      · intro h1 x
        have := h1 (f x) (hst x)
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl] at this
        exact (iso_sat H β f hst hsurj hinj hmem φ _).1 this
      · intro h1 y hy
        obtain ⟨x, rfl⟩ := hsurj y hy
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl]
        exact (iso_sat H β f hst hsurj hinj hmem φ _).2 (h1 x)
  | .ex φ, ρ => by
      simp only [SatStage, SatFull]
      constructor
      · intro ⟨y, hy, h1⟩
        obtain ⟨x, rfl⟩ := hsurj y hy
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl] at h1
        exact ⟨x, (iso_sat H β f hst hsurj hinj hmem φ _).1 h1⟩
      · intro ⟨x, h1⟩
        refine ⟨f x, hst x, ?_⟩
        rw [show extendEnv (fun k => f (ρ k)) (f x) = (fun j => f (extendEnv ρ x j)) from
          funext fun j => by cases j <;> rfl]
        exact (iso_sat H β f hst hsurj hinj hmem φ _).2 h1

/-! ### The concrete separation model -/

/-- Elements: the set `a`, its members `x i`, and chain nodes `c i j d` (level `j` above `x i`,
with `d` further nodes above it). -/
inductive U where
  | a : U
  | x : Nat → U
  | c : Nat → Nat → Nat → U

def Umem : U → U → Prop
  | .x _, .a => True
  | .x i, .c i' j _ => j = 0 ∧ i = i'
  | .c i j d, .c i' j' d' => i = i' ∧ j' = j + 1 ∧ d = d' + 1
  | _, _ => False

def Ustage (n : Nat) : U → Prop
  | .c i _ d => i < n ∨ 0 < d
  | _ => True

theorem Ustage_mono {m n : Nat} (h : m ≤ n) : ∀ u, Ustage m u → Ustage n u
  | .a, _ => trivial
  | .x _, _ => trivial
  | .c i j d, hu => by
      simp only [Ustage] at hu ⊢
      omega

abbrev Hm : CumHierarchy where
  Idx := Nat
  Univ := U
  mem := Umem
  stage := Ustage
  trans_stage := by
    intro β u v huv hv
    cases u with
    | a => trivial
    | x i => trivial
    | c i j d =>
      cases v with
      | a => exact huv.elim
      | x _ => exact huv.elim
      | c i' j' d' =>
        simp only [Umem] at huv
        simp only [Ustage]
        omega
  directed := fun β₁ β₂ => ⟨β₁ + β₂, fun u hu => hu.elim
    (Ustage_mono (by omega) u) (Ustage_mono (by omega) u)⟩
  covering := fun u => match u with
    | .a => ⟨0, trivial⟩
    | .x _ => ⟨0, trivial⟩
    | .c i _ _ => ⟨i + 1, Or.inl (by omega)⟩

def Urank : U → Nat
  | .a => 1
  | .x _ => 0
  | .c _ j _ => j + 1

theorem Umem_rank : ∀ u v, Umem u v → Urank u < Urank v
  | .x _, .a, _ => by simp only [Urank]; omega
  | .x _, .c _ _ _, _ => by simp only [Urank]; omega
  | .c _ _ _, .c _ _ _, h => by simp only [Umem] at h; simp only [Urank]; omega
  | .a, _, h => by cases h
  | .x _, .x _, h => by cases h
  | .c _ _ _, .a, h => by cases h
  | .c _ _ _, .x _, h => by cases h

theorem Hm_wf : WellFounded Hm.mem :=
  Subrelation.wf (fun {u v} h => Umem_rank u v h) (InvImage.wf Urank Nat.lt_wfRel.wf)

/-- Shift isomorphism of the universe onto stage `n`. -/
def Ushift (n : Nat) : U → U
  | .c i j d => if i < n then .c i j d else .c i j (d + 1)
  | u => u

theorem Ushift_stage (n : Nat) : ∀ u, Ustage n (Ushift n u)
  | .a => trivial
  | .x _ => trivial
  | .c i j d => by
      simp only [Ushift]
      by_cases h : i < n
      · rw [if_pos h]; exact Or.inl h
      · rw [if_neg h]; exact Or.inr (by omega)

theorem Ushift_surj (n : Nat) : ∀ v, Ustage n v → ∃ u, Ushift n u = v
  | .a, _ => ⟨.a, rfl⟩
  | .x i, _ => ⟨.x i, rfl⟩
  | .c i j d, hv => by
      by_cases h : i < n
      · exact ⟨.c i j d, by simp only [Ushift]; rw [if_pos h]⟩
      · have hd : 0 < d := by simp only [Ustage] at hv; omega
        refine ⟨.c i j (d - 1), ?_⟩
        simp only [Ushift]; rw [if_neg h]
        have : d - 1 + 1 = d := by omega
        rw [this]

theorem Ushift_c (n i j d : Nat) : ∃ d', Ushift n (.c i j d) = .c i j d' ∧ (i < n → d' = d) ∧
    (¬ i < n → d' = d + 1) := by
  by_cases h : i < n
  · exact ⟨d, by simp only [Ushift]; rw [if_pos h], fun _ => rfl, fun h' => absurd h h'⟩
  · exact ⟨d + 1, by simp only [Ushift]; rw [if_neg h], fun h' => absurd h' h, fun _ => rfl⟩

theorem Ushift_inj (n : Nat) : ∀ u v, Ushift n u = Ushift n v → u = v
  | .a, .a, _ => rfl
  | .x i, .x i', h => h
  | .a, .x _, h => by cases h
  | .x _, .a, h => by cases h
  | .a, .c i j d, h => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i j d
      rw [h1] at h; cases h
  | .x _, .c i j d, h => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i j d
      rw [h1] at h; cases h
  | .c i j d, .a, h => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i j d
      rw [h1] at h; cases h
  | .c i j d, .x _, h => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i j d
      rw [h1] at h; cases h
  | .c i j d, .c i' j' e, h => by
      obtain ⟨d', h1, h2, h3⟩ := Ushift_c n i j d
      obtain ⟨e', h1', h2', h3'⟩ := Ushift_c n i' j' e
      rw [h1, h1'] at h
      cases h
      by_cases hi : i < n
      · have := h2 hi; have := h2' hi
        have : d = e := by omega
        rw [this]
      · have := h3 hi; have := h3' hi
        have : d = e := by omega
        rw [this]

theorem Ushift_mem (n : Nat) : ∀ u v, Umem (Ushift n u) (Ushift n v) ↔ Umem u v
  | .a, v => by
      show Umem .a (Ushift n v) ↔ Umem .a v
      cases v <;> (try simp only [Ushift]) <;> exact Iff.rfl
  | .x i, .a => Iff.rfl
  | .x i, .x _ => Iff.rfl
  | .x i, .c i' j d => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i' j d
      show Umem (.x i) (Ushift n (.c i' j d)) ↔ _
      rw [h1]; exact Iff.rfl
  | .c i j d, .a => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i j d
      rw [h1]; exact Iff.rfl
  | .c i j d, .x _ => by
      obtain ⟨d', h1, _, _⟩ := Ushift_c n i j d
      rw [h1]; exact Iff.rfl
  | .c i j d, .c i' j' e => by
      obtain ⟨d', h1, h2, h3⟩ := Ushift_c n i j d
      obtain ⟨e', h1', h2', h3'⟩ := Ushift_c n i' j' e
      rw [h1, h1']
      simp only [Umem]
      by_cases hi : i < n
      · have := h2 hi
        by_cases hi' : i' < n
        · have := h2' hi'; constructor <;> intro h <;> omega
        · have := h3' hi'; constructor <;> intro h <;> omega
      · have := h3 hi
        by_cases hi' : i' < n
        · have := h2' hi'; constructor <;> intro h <;> omega
        · have := h3' hi'; constructor <;> intro h <;> omega

/-- Index of an element (for choosing a large enough stage). -/
def Uidx : U → Nat
  | .c i _ _ => i + 1
  | _ => 0

theorem Ushift_fix (n : Nat) : ∀ u, Uidx u ≤ n → Ushift n u = u
  | .a, _ => rfl
  | .x _, _ => rfl
  | .c i j d, h => by
      simp only [Uidx] at h
      simp only [Ushift]; rw [if_pos (by omega)]

def sumTo (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo g N + g N

theorem le_sumTo (g : Nat → Nat) : ∀ N k, k < N → g k ≤ sumTo g N
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | N + 1, k, h => by
      simp only [sumTo]
      by_cases hk : k = N
      · rw [hk]; omega
      · have := le_sumTo g N k (by omega); omega

theorem Hm_full : FullReflecting Hm := by
  intro φ ρ hb hs
  obtain ⟨m, hm⟩ := hb
  let N := fvb φ
  let n : Nat := m + sumTo (fun k => Uidx (ρ k)) N
  have hfix : ∀ k, k < fvb φ → Ushift n (ρ k) = ρ k := fun k hk =>
    Ushift_fix n (ρ k) (by have := le_sumTo (fun k => Uidx (ρ k)) N k hk; omega)
  have hiso := (iso_sat Hm n (Ushift n) (Ushift_stage n) (Ushift_surj n) (Ushift_inj n)
    (Ushift_mem n) φ ρ).2 hs
  refine ⟨n, fun k => Ustage_mono (by omega) (ρ k) (hm k), ?_⟩
  exact (satStage_agree Hm n φ _ _ (fun k hk => hfix k hk)).1 hiso

theorem Hm_noSE (β : Hm.Idx) : ¬ SigmaElemStage 1 Hm β := by
  intro hel
  have h := hel (.ex (.mem 1 0)) (fun _ => U.c β 0 1) (IsSigma.ex (IsSigma.of_delta0 trivial))
    (fun _ => Or.inr (by omega))
  have hf : SatFull Hm (fun _ => U.c β 0 1) (.ex (.mem 1 0)) :=
    ⟨U.c β 1 0, show Umem (U.c β 0 1) (U.c β 1 0) from ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨y, hy, hm⟩ := h.2 hf
  change Ustage β y at hy
  change Umem (U.c β 0 1) y at hm
  cases y with
  | a => exact hm.elim
  | x _ => exact hm.elim
  | c i j d =>
    simp only [Umem] at hm
    simp only [Ustage] at hy
    omega

/-- The `Σ₂` (indeed `Π₁`) relation: `x ∈ y`, `y ≠ a`, `y` is a member of nothing. -/
def phi2 : SetForm :=
  .imp (.imp (.mem 1 0) (.imp (.imp (.imp (.imp (.eq 0 2) .bot)
    (.imp (.all (.imp (.mem 1 0) .bot)) .bot)) .bot) .bot)) .bot

theorem phi2_sigma : IsSigma 2 phi2 :=
  IsSigma.of_pi (IsPi.imp (IsSigma.imp (IsPi.of_delta0 trivial)
    (IsSigma.imp (IsPi.imp (IsSigma.imp (IsPi.of_delta0 ⟨trivial, trivial⟩)
      (IsSigma.imp (IsPi.all (IsPi.of_delta0 ⟨trivial, trivial⟩)) (IsSigma.of_delta0 trivial)))
      (IsPi.of_delta0 trivial)) (IsSigma.of_delta0 trivial))) (IsPi.of_delta0 trivial))

theorem phi2_sat (ρ : Nat → U) (u v : U) :
    SatFull Hm (extendEnv (extendEnv ρ u) v) phi2 ↔
      (Umem u v ∧ ¬ v = ρ 0 ∧ ∀ w, ¬ Umem v w) := by
  show ((Umem u v → ((((v = ρ 0 → False) → ((∀ w, Umem v w → False) → False)) → False) → False))
    → False) ↔ _
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun h1 => h fun h2 => absurd h2 h1,
      fun h1 => h fun _ hQ => hQ fun hNE _ => hNE h1,
      fun w hw => h fun _ hQ => hQ fun _ hA => hA w hw⟩
  · intro ⟨h1, h2, h3⟩ hh
    exact hh h1 fun k => k h2 h3

theorem phi2_iff (i : Nat) (v : U) :
    (Umem (.x i) v ∧ ¬ v = U.a ∧ ∀ w, ¬ Umem v w) ↔ v = .c i 0 0 := by
  constructor
  · intro ⟨h1, h2, h3⟩
    cases v with
    | a => exact absurd rfl h2
    | x _ => exact h1.elim
    | c i' j d =>
      simp only [Umem] at h1
      cases d with
      | zero => rw [h1.1, h1.2]
      | succ d => exact absurd (show Umem (.c i' j (d + 1)) (.c i' (j + 1) d) from
          ⟨rfl, rfl, rfl⟩) (h3 _)
  · intro h
    rw [h]
    refine ⟨⟨rfl, rfl⟩, ⟨fun h => U.noConfusion h, fun w hw => ?_⟩⟩
    cases w with
    | a => exact hw
    | x _ => exact hw
    | c _ _ _ => simp only [Umem] at hw; omega

theorem Hm_noColl : ¬ SigmaCollection 2 Hm := by
  intro hc
  obtain ⟨n, hn⟩ := hc phi2 (fun _ => U.a) U.a phi2_sigma ⟨0, fun _ => trivial⟩ (fun u hu => by
    cases u with
    | a => exact hu.elim
    | c _ _ _ => exact hu.elim
    | x i => exact ⟨U.c i 0 0, (phi2_sat _ _ _).2 ((phi2_iff i _).2 rfl)⟩)
  obtain ⟨y, hy, hs⟩ := hn (U.x n) trivial
  have := (phi2_iff n y).1 ((phi2_sat _ _ _).1 hs)
  rw [this] at hy
  change n < n ∨ 0 < 0 at hy
  exact hy.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)

theorem Hm_noAdm : ¬ SigmaAdmissible 2 Hm := by
  intro hc
  obtain ⟨n, hn⟩ := hc phi2 (fun _ => U.a) U.a phi2_sigma ⟨0, fun _ => trivial⟩ (fun u hu => by
    cases u with
    | a => exact hu.elim
    | c _ _ _ => exact hu.elim
    | x i =>
      refine ⟨U.c i 0 0, (phi2_sat _ _ _).2 ((phi2_iff i _).2 rfl), fun y' hy' => ?_⟩
      exact (phi2_iff i y').1 ((phi2_sat _ _ _).1 hy'))
  have hy := hn (U.x n) (U.c n 0 0) trivial ((phi2_sat _ _ _).2 ((phi2_iff n _).2 rfl))
  change n < n ∨ 0 < 0 at hy
  exact hy.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)

theorem part4 : ∃ H : CumHierarchy,
      WellFounded H.mem ∧
      FullReflecting H ∧
      (∀ k : Nat, PiReflecting k H) ∧
      SigmaCollection 1 H ∧
      SigmaAdmissible 1 H ∧
      ¬ SigmaCollection 2 H ∧
      ¬ SigmaAdmissible 2 H ∧
      (∀ β : H.Idx, ¬ SigmaElemStage 1 H β) ∧
      ¬ SigmaElemPiReflecting 1 3 H := by
  have hpi : ∀ k, PiReflecting k Hm := fun k φ ρ _ hb hs => Hm_full φ ρ hb hs
  refine ⟨Hm, Hm_wf, Hm_full, hpi, (part3 Hm (hpi 2)).1, (part3 Hm (hpi 2)).2,
    Hm_noColl, Hm_noAdm, Hm_noSE, fun h => ?_⟩
  obtain ⟨β, _, hel, _⟩ := h (.imp .bot .bot) (fun _ => U.a) (IsPi.of_delta0 ⟨trivial, trivial⟩)
    ⟨0, fun _ => trivial⟩ (fun h => h)
  exact Hm_noSE β hel

end D226
end OMA.S_mo_431655

theorem OMA.solution : type_of% @OMA.S_mo_431655.main :=
  ⟨fun H β n => OMA.S_mo_431655.D226.part1 H β n,
   fun n H h => OMA.S_mo_431655.D226.part2 n H h,
   fun H h => OMA.S_mo_431655.D226.part3 H h,
   OMA.S_mo_431655.D226.part4⟩

