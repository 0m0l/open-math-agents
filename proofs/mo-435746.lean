import OMAStatements.S_mo_435746

open OMA.S_mo_435746

/-! ### Section 1: Cantor Pairing and Unpairing -/

private lemma even_mul_succ (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      simp [Nat.mul_add, Nat.add_mul]
      omega
    rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ih]

private lemma two_mul_pair (a b : Nat) :
    2 * pair a b = (a + b) * (a + b + 1) + 2 * b := by
  unfold pair
  rw [Nat.mul_add, even_mul_succ]

private lemma pair_eq_iff (a b p : Nat) :
    2 * p = (a + b) * (a + b + 1) + 2 * b ↔ p = pair a b := by
  rw [← two_mul_pair]
  omega

private lemma pair_ge_sum (a b : Nat) : a + b ≤ pair a b := by
  have h := two_mul_pair a b
  have h1 : a + b ≤ (a + b) * (a + b + 1) / 2 + b := by
    cases hsum : a + b with
    | zero => omega
    | succ d =>
      have h2 : 2 * (d + 1) ≤ (d + 1) * (d + 1 + 1) := by
        have : (d + 1) * 2 ≤ (d + 1) * (d + 1 + 1) := Nat.mul_le_mul_left (d + 1) (by omega)
        omega
      have h3 := even_mul_succ (d + 1)
      omega
  exact h1

private lemma unpairFuel_spec : ∀ (d fuel k b : Nat), d ≤ fuel → b ≤ d + k →
    unpairFuel fuel ((d + k) * (d + k + 1) / 2 - k * (k + 1) / 2 + b) k = (d + k - b, b)
  | 0, fuel, k, b, _, hb => by
    have hsub : (0 + k) * (0 + k + 1) / 2 - k * (k + 1) / 2 + b = b := by simp
    rw [hsub]
    simp only [Nat.zero_add] at hb ⊢
    cases fuel with
    | zero => rfl
    | succ fuel =>
      unfold unpairFuel
      rw [if_pos hb]
  | d + 1, 0, _, _, hle, _ => by omega
  | d + 1, fuel + 1, k, b, hle, hb => by
    have htri : (d + 1 + k) * (d + 1 + k + 1) / 2 - k * (k + 1) / 2 =
        (d + (k + 1)) * (d + (k + 1) + 1) / 2 - (k + 1) * (k + 2) / 2 + (k + 1) := by
      have h1 := even_mul_succ (d + 1 + k)
      have h2 := even_mul_succ k
      have h3 := even_mul_succ (k + 1)
      have h4 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      have h5 : (k + 1) * (k + 2) ≤ (d + 1 + k) * (d + 1 + k + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h6 : d + 1 + k = d + (k + 1) := by omega
      rw [h6] at h1 h5 ⊢
      omega
    have hgt : ¬ ((d + 1 + k) * (d + 1 + k + 1) / 2 - k * (k + 1) / 2 + b ≤ k) := by
      rw [htri]; omega
    unfold unpairFuel
    rw [if_neg hgt]
    have hsub : (d + 1 + k) * (d + 1 + k + 1) / 2 - k * (k + 1) / 2 + b - (k + 1) =
        (d + (k + 1)) * (d + (k + 1) + 1) / 2 - (k + 1) * (k + 2) / 2 + b := by
      rw [htri]; omega
    rw [hsub]
    have ih := unpairFuel_spec d fuel (k + 1) b (by omega) (by omega)
    have heq : d + (k + 1) - b = d + 1 + k - b := by omega
    rw [heq] at ih
    exact ih

private lemma unpair_pair (a b : Nat) : unpairFuel (pair a b) (pair a b) 0 = (a, b) := by
  have h := unpairFuel_spec (a + b) (pair a b) 0 b (pair_ge_sum a b) (by omega)
  have h1 : (a + b + 0) * (a + b + 0 + 1) / 2 - 0 * (0 + 1) / 2 + b = pair a b := by
    unfold pair; simp
  have h2 : a + b + 0 - b = a := by omega
  rw [h1, h2] at h
  exact h

private lemma unpair1_pair (a b : Nat) : unpair1 (pair a b) = a := by
  unfold unpair1; rw [unpair_pair]

private lemma unpair2_pair (a b : Nat) : unpair2 (pair a b) = b := by
  unfold unpair2; rw [unpair_pair]

private lemma pair_surj (z : Nat) : ∃ a b, pair a b = z := by
  induction z with
  | zero => exact ⟨0, 0, rfl⟩
  | succ z ih =>
    rcases ih with ⟨a, b, hab⟩
    cases a with
    | zero =>
      refine ⟨b + 1, 0, ?_⟩
      have h1 := two_mul_pair 0 b
      have h2 := two_mul_pair (b + 1) 0
      simp [Nat.mul_add, Nat.add_mul] at h1 h2
      omega
    | succ a =>
      refine ⟨a, b + 1, ?_⟩
      have h1 := two_mul_pair (a + 1) b
      have h2 := two_mul_pair a (b + 1)
      have hsum : a + 1 + b = a + (b + 1) := by omega
      rw [hsum] at h1
      omega

private lemma pair_unpair (z : Nat) : pair (unpair1 z) (unpair2 z) = z := by
  rcases pair_surj z with ⟨a, b, rfl⟩
  rw [unpair1_pair, unpair2_pair]

private lemma unpair1_le (z : Nat) : unpair1 z ≤ z := by
  have h1 := pair_ge_sum (unpair1 z) (unpair2 z)
  rw [pair_unpair] at h1
  omega

private lemma unpair2_le (z : Nat) : unpair2 z ≤ z := by
  have h1 := pair_ge_sum (unpair1 z) (unpair2 z)
  rw [pair_unpair] at h1
  omega

/-! ### Section 2: Part 1 — Determinism and Continuity of `K2App` -/

private lemma k2App_det (α β γ₁ γ₂ : Nat → Nat)
    (h1 : K2App α β γ₁) (h2 : K2App α β γ₂) : γ₁ = γ₂ := by
  funext n
  rcases h1 n with ⟨k₁, h1lt, h1eq⟩
  rcases h2 n with ⟨k₂, h2lt, h2eq⟩
  by_cases hlt : k₁ < k₂
  · have := h2lt k₁ hlt; rw [h1eq] at this; omega
  · by_cases hgt : k₂ < k₁
    · have := h1lt k₂ hgt; rw [h2eq] at this; omega
    · have heq : k₁ = k₂ := by omega
      subst heq
      rw [h1eq] at h2eq
      omega

private lemma rawPrefix_congr (β β' : Nat → Nat) : ∀ k,
    (∀ j, j < k → β' j = β j) → rawPrefix β' k = rawPrefix β k
  | 0, _ => rfl
  | k + 1, h => by
    unfold rawPrefix
    rw [rawPrefix_congr β β' k (fun j hj => h j (by omega)), h k (by omega)]

private lemma k2App_cont (α β γ : Nat → Nat) (h : K2App α β γ) (n : Nat) :
    ∃ k, ∀ β' γ', (∀ j, j < k → β' j = β j) → K2App α β' γ' → γ' n = γ n := by
  rcases h n with ⟨k, hlt, heq⟩
  refine ⟨k, fun β' γ' hagree h' => ?_⟩
  rcases h' n with ⟨k', hlt', heq'⟩
  by_cases h1 : k' < k
  · have hp := rawPrefix_congr β β' k' (fun j hj => hagree j (by omega))
    rw [hp] at heq'
    have := hlt k' h1
    rw [heq'] at this; omega
  · by_cases h2 : k < k'
    · have hp := rawPrefix_congr β β' k hagree
      have := hlt' k h2
      rw [hp, heq] at this; omega
    · have hk : k' = k := by omega
      subst hk
      have hp := rawPrefix_congr β β' k' hagree
      rw [hp, heq] at heq'
      omega

/-! ### Section 3: Part 2 — Classical Soundness and Completeness of `Realizes` -/

private def k2PairFn (α₁ α₂ : Nat → Nat) : Nat → Nat :=
  fun n => if n % 2 = 0 then α₁ (n / 2) else α₂ (n / 2)

private lemma k2Fst_k2PairFn (α₁ α₂ : Nat → Nat) : k2Fst (k2PairFn α₁ α₂) = α₁ := by
  funext n
  unfold k2Fst k2PairFn
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  rw [if_pos h1, h2]

private lemma k2Snd_k2PairFn (α₁ α₂ : Nat → Nat) : k2Snd (k2PairFn α₁ α₂) = α₂ := by
  funext n
  unfold k2Snd k2PairFn
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [if_neg h1, h2]

private lemma k2Tail_consEnv (a : Nat) (α : Nat → Nat) : k2Tail (consEnv a α) = α := by
  funext n; rfl

private lemma k2App_const (γ : Nat → Nat) (β : Nat → Nat) :
    K2App (fun z => γ (unpair1 z) + 1) β γ := by
  intro n
  refine ⟨0, fun j hj => by omega, ?_⟩
  dsimp only
  rw [unpair1_pair]

private lemma realizes_iff_holds (O : Nat → Nat → Prop) (φ : ArithFormula) :
    ∀ ρ, (∃ α, Realizes O α ρ φ) ↔ Holds O ρ φ := by
  induction φ with
  | eq s t =>
    intro ρ
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | bot =>
    intro ρ
    exact ⟨fun ⟨_, h⟩ => h, fun h => False.elim h⟩
  | pred idx t =>
    intro ρ
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | conj φ ψ ihφ ihψ =>
    intro ρ
    constructor
    · rintro ⟨α, h1, h2⟩
      exact ⟨(ihφ ρ).mp ⟨k2Fst α, h1⟩, (ihψ ρ).mp ⟨k2Snd α, h2⟩⟩
    · rintro ⟨h1, h2⟩
      rcases (ihφ ρ).mpr h1 with ⟨α₁, hα₁⟩
      rcases (ihψ ρ).mpr h2 with ⟨α₂, hα₂⟩
      refine ⟨k2PairFn α₁ α₂, ?_, ?_⟩
      · rw [k2Fst_k2PairFn]; exact hα₁
      · rw [k2Snd_k2PairFn]; exact hα₂
  | disj φ ψ ihφ ihψ =>
    intro ρ
    constructor
    · rintro ⟨α, ⟨_, h1⟩ | ⟨_, h2⟩⟩
      · exact Or.inl ((ihφ ρ).mp ⟨k2Tail α, h1⟩)
      · exact Or.inr ((ihψ ρ).mp ⟨k2Tail α, h2⟩)
    · rintro (h1 | h2)
      · rcases (ihφ ρ).mpr h1 with ⟨α, hα⟩
        exact ⟨consEnv 0 α, Or.inl ⟨rfl, by rw [k2Tail_consEnv]; exact hα⟩⟩
      · rcases (ihψ ρ).mpr h2 with ⟨α, hα⟩
        exact ⟨consEnv 1 α, Or.inr ⟨(fun h => by cases h), by rw [k2Tail_consEnv]; exact hα⟩⟩
  | imp φ ψ ihφ ihψ =>
    intro ρ
    constructor
    · rintro ⟨α, hα⟩ hφ
      rcases (ihφ ρ).mpr hφ with ⟨β, hβ⟩
      rcases hα β hβ with ⟨γ, _, hγ⟩
      exact (ihψ ρ).mp ⟨γ, hγ⟩
    · intro h
      by_cases hφ : Holds O ρ φ
      · rcases (ihψ ρ).mpr (h hφ) with ⟨γ, hγ⟩
        exact ⟨fun z => γ (unpair1 z) + 1, fun β _ => ⟨γ, k2App_const γ β, hγ⟩⟩
      · exact ⟨fun _ => 0, fun β hβ => False.elim (hφ ((ihφ ρ).mp ⟨β, hβ⟩))⟩
  | all φ ihφ =>
    intro ρ
    constructor
    · rintro ⟨α, hα⟩ n
      exact (ihφ (consEnv n ρ)).mp ⟨k2Slice α n, hα n⟩
    · intro h
      have hex : ∀ n, ∃ α, Realizes O α (consEnv n ρ) φ :=
        fun n => (ihφ (consEnv n ρ)).mpr (h n)
      refine ⟨fun z => Classical.choose (hex (unpair1 z)) (unpair2 z), fun n => ?_⟩
      have hslice : k2Slice (fun z => Classical.choose (hex (unpair1 z)) (unpair2 z)) n =
          Classical.choose (hex n) := by
        funext m; unfold k2Slice; dsimp only; rw [unpair1_pair, unpair2_pair]
      rw [hslice]
      exact Classical.choose_spec (hex n)
  | ex φ ihφ =>
    intro ρ
    constructor
    · rintro ⟨α, hα⟩
      exact ⟨α 0, (ihφ (consEnv (α 0) ρ)).mp ⟨k2Tail α, hα⟩⟩
    · rintro ⟨n, hn⟩
      rcases (ihφ (consEnv n ρ)).mpr hn with ⟨α, hα⟩
      refine ⟨consEnv n α, ?_⟩
      dsimp only [Realizes, consEnv]
      rw [k2Tail_consEnv]
      exact hα

private lemma ct_sound (O : Nat → Nat → Prop) (φ : ArithFormula) (ρ : Nat → Nat)
    (h : ConstructivelyTrue O ρ φ) : Holds O ρ φ := by
  rcases h with ⟨α, _, hα⟩
  exact (realizes_iff_holds O φ ρ).mp ⟨α, hα⟩

/-! ### Section 4: Kleene Partial Recursive Codes and Part 3 -/

private lemma rfindAux_mono {f₁ f₂ : Nat → Option Nat}
    (hf : ∀ k v, f₁ k = some v → f₂ k = some v) :
    ∀ {rem₁ rem₂ k v}, rem₁ ≤ rem₂ → rfindAux f₁ rem₁ k = some v → rfindAux f₂ rem₂ k = some v
  | 0, _, _, _, _, h => by simp [rfindAux] at h
  | rem₁ + 1, 0, _, _, hle, _ => by omega
  | rem₁ + 1, rem₂ + 1, k, v, hle, h => by
    unfold rfindAux at h ⊢
    cases hk : f₁ k with
    | none => rw [hk] at h; simp at h
    | some u =>
      rw [hk] at h
      rw [hf k u hk]
      cases u with
      | zero => exact h
      | succ u => exact rfindAux_mono hf (by omega) h

private lemma evalCode_mono : ∀ {s₁ s₂ e n v},
    s₁ ≤ s₂ → evalCode s₁ e n = some v → evalCode s₂ e n = some v
  | 0, _, _, _, _, _, h => by simp [evalCode] at h
  | s₁ + 1, 0, _, _, _, hle, _ => by omega
  | s₁ + 1, s₂ + 1, e, n, v, hle, h => by
    unfold evalCode at h ⊢
    dsimp only at h ⊢
    have hle' : s₁ ≤ s₂ := by omega
    cases htag : unpair1 e with
    | zero => rw [htag] at h; exact h
    | succ t1 =>
      rw [htag] at h
      cases t1 with
      | zero => exact h
      | succ t2 =>
        cases t2 with
        | zero => exact h
        | succ t3 =>
          cases t3 with
          | zero => exact h
          | succ t4 =>
            cases t4 with
            | zero =>
              cases h1 : evalCode s₁ (unpair1 (unpair2 e)) n with
              | none => rw [h1] at h; simp at h
              | some v1 =>
                cases h2 : evalCode s₁ (unpair2 (unpair2 e)) n with
                | none => rw [h1, h2] at h; simp at h
                | some v2 =>
                  rw [h1, h2] at h
                  rw [evalCode_mono hle' h1, evalCode_mono hle' h2]
                  exact h
            | succ t5 =>
              cases t5 with
              | zero =>
                cases h1 : evalCode s₁ (unpair2 (unpair2 e)) n with
                | none => rw [h1] at h; simp at h
                | some v2 =>
                  rw [h1] at h
                  rw [evalCode_mono hle' h1]
                  exact evalCode_mono hle' h
              | succ t6 =>
                cases t6 with
                | zero =>
                  cases hy : unpair2 n with
                  | zero =>
                    rw [hy] at h
                    exact evalCode_mono hle' h
                  | succ y' =>
                    rw [hy] at h
                    dsimp only at h ⊢
                    cases hr : evalCode s₁ e (pair (unpair1 n) y') with
                    | none => rw [hr] at h; simp at h
                    | some r =>
                      rw [hr] at h
                      rw [evalCode_mono hle' hr]
                      exact evalCode_mono hle' h
                | succ _ =>
                  exact rfindAux_mono (fun k u hk => evalCode_mono hle' hk) (by omega) h

private lemma evalCode_det {s₁ s₂ e n v₁ v₂}
    (h1 : evalCode s₁ e n = some v₁) (h2 : evalCode s₂ e n = some v₂) : v₁ = v₂ := by
  have m1 := evalCode_mono (Nat.le_max_left s₁ s₂) h1
  have m2 := evalCode_mono (Nat.le_max_right s₁ s₂) h2
  rw [m1] at m2
  exact Option.some.inj m2

private def Computes (e : Nat) (f : Nat → Nat) : Prop :=
  ∀ n, ∃ s, evalCode s e n = some (f n)

private lemma computable_of_computes {e : Nat} {f g : Nat → Nat}
    (hf : Computes e f) (hfg : ∀ n, f n = g n) : Computable g :=
  ⟨e, fun n => by rcases hf n with ⟨s, hs⟩; exact ⟨s, by rw [← hfg n]; exact hs⟩⟩

private def kZero : Nat := pair 0 0
private def kSucc : Nat := pair 1 0
private def kLeft : Nat := pair 2 0
private def kRight : Nat := pair 3 0
private def kPair (e₁ e₂ : Nat) : Nat := pair 4 (pair e₁ e₂)
private def kComp (e₁ e₂ : Nat) : Nat := pair 5 (pair e₁ e₂)
private def kPrec (e₁ e₂ : Nat) : Nat := pair 6 (pair e₁ e₂)
private def kRfind (p : Nat) : Nat := pair 7 p
private def kId : Nat := kPair kLeft kRight

private def kConst : Nat → Nat
  | 0 => kZero
  | c + 1 => kComp kSucc (kConst c)

private lemma computes_kZero : Computes kZero (fun _ => 0) :=
  fun n => ⟨1, by unfold evalCode kZero; rw [unpair1_pair]; rfl⟩

private lemma computes_kSucc : Computes kSucc (fun n => n + 1) :=
  fun n => ⟨1, by unfold evalCode kSucc; rw [unpair1_pair]; rfl⟩

private lemma computes_kLeft : Computes kLeft unpair1 :=
  fun n => ⟨1, by unfold evalCode kLeft; rw [unpair1_pair]; rfl⟩

private lemma computes_kRight : Computes kRight unpair2 :=
  fun n => ⟨1, by unfold evalCode kRight; rw [unpair1_pair]; rfl⟩

private lemma computes_kPair {e₁ e₂ f₁ f₂} (h1 : Computes e₁ f₁) (h2 : Computes e₂ f₂) :
    Computes (kPair e₁ e₂) (fun n => pair (f₁ n) (f₂ n)) := by
  intro n
  rcases h1 n with ⟨s1, hs1⟩
  rcases h2 n with ⟨s2, hs2⟩
  refine ⟨Nat.max s1 s2 + 1, ?_⟩
  unfold evalCode kPair
  rw [unpair1_pair, unpair2_pair]
  dsimp only
  rw [unpair1_pair, unpair2_pair]
  rw [evalCode_mono (Nat.le_max_left s1 s2) hs1, evalCode_mono (Nat.le_max_right s1 s2) hs2]
  rfl

private lemma computes_kComp {e₁ e₂ f₁ f₂} (h1 : Computes e₁ f₁) (h2 : Computes e₂ f₂) :
    Computes (kComp e₁ e₂) (fun n => f₁ (f₂ n)) := by
  intro n
  rcases h2 n with ⟨s2, hs2⟩
  rcases h1 (f₂ n) with ⟨s1, hs1⟩
  refine ⟨Nat.max s1 s2 + 1, ?_⟩
  unfold evalCode kComp
  rw [unpair1_pair, unpair2_pair]
  dsimp only
  rw [unpair1_pair, unpair2_pair]
  rw [evalCode_mono (Nat.le_max_right s1 s2) hs2]
  dsimp only
  rw [evalCode_mono (Nat.le_max_left s1 s2) hs1]
  rfl

private lemma computes_kId : Computes kId (fun n => n) := by
  intro n
  rcases computes_kPair computes_kLeft computes_kRight n with ⟨s, hs⟩
  dsimp only at hs
  rw [pair_unpair] at hs
  exact ⟨s, hs⟩

private lemma computes_kConst (c : Nat) : Computes (kConst c) (fun _ => c) := by
  induction c with
  | zero => exact computes_kZero
  | succ c ih => exact computes_kComp (f₁ := fun n => n + 1) computes_kSucc ih

private lemma computes_kPrec {e₁ e₂ f₁ f₂} (h1 : Computes e₁ f₁) (h2 : Computes e₂ f₂) :
    Computes (kPrec e₁ e₂)
      (fun z => Nat.rec (f₁ (unpair1 z)) (fun y' r => f₂ (pair (unpair1 z) (pair y' r))) (unpair2 z)) := by
  intro z
  have haux : ∀ x y, ∃ s, evalCode s (kPrec e₁ e₂) (pair x y) =
      some (Nat.rec (f₁ x) (fun y' r => f₂ (pair x (pair y' r))) y) := by
    intro x y
    induction y with
    | zero =>
      rcases h1 x with ⟨s1, hs1⟩
      refine ⟨s1 + 1, ?_⟩
      unfold evalCode kPrec
      rw [unpair1_pair, unpair2_pair]
      dsimp only
      rw [unpair1_pair, unpair2_pair, unpair1_pair]
      exact hs1
    | succ y' ih =>
      rcases ih with ⟨sr, hsr⟩
      let r := Nat.rec (motive := fun _ => Nat) (f₁ x) (fun y' r => f₂ (pair x (pair y' r))) y'
      rcases h2 (pair x (pair y' r)) with ⟨s2, hs2⟩
      refine ⟨Nat.max sr s2 + 1, ?_⟩
      unfold evalCode
      have ht1 : unpair1 (kPrec e₁ e₂) = 6 := unpair1_pair 6 (pair e₁ e₂)
      have ht2 : unpair2 (kPrec e₁ e₂) = pair e₁ e₂ := unpair2_pair 6 (pair e₁ e₂)
      rw [ht1, ht2]
      dsimp only
      rw [unpair1_pair, unpair2_pair, unpair2_pair]
      dsimp only
      rw [evalCode_mono (Nat.le_max_left sr s2) hsr]
      dsimp only
      rw [evalCode_mono (Nat.le_max_right sr s2) hs2]
      rfl
  rcases haux (unpair1 z) (unpair2 z) with ⟨s, hs⟩
  rw [pair_unpair] at hs
  exact ⟨s, hs⟩

private def kIfZero (ec et ee : Nat) : Nat :=
  kComp (kPrec et (kComp ee kLeft)) (kPair kId ec)

private lemma computes_kIfZero {ec et ee fc ft fe}
    (hc : Computes ec fc) (ht : Computes et ft) (he : Computes ee fe) :
    Computes (kIfZero ec et ee) (fun n => if fc n = 0 then ft n else fe n) := by
  intro n
  have h1 := computes_kComp (computes_kPrec ht (computes_kComp he computes_kLeft))
    (computes_kPair computes_kId hc) n
  rcases h1 with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  dsimp only at hs
  rw [unpair1_pair, unpair2_pair] at hs
  cases hfc : fc n with
  | zero =>
    rw [hfc] at hs
    dsimp only
    rw [if_pos hfc]
    exact hs
  | succ c =>
    rw [hfc] at hs
    dsimp only at hs ⊢
    rw [unpair1_pair] at hs
    rw [if_neg (by omega)]
    exact hs

private lemma computable_congr {f g : Nat → Nat} (hf : Computable f) (hfg : ∀ n, f n = g n) :
    Computable g := by
  rcases hf with ⟨e, he⟩
  exact computable_of_computes he hfg

private lemma computable_zero : Computable (fun _ => 0) := ⟨kZero, computes_kZero⟩
private lemma computable_succ : Computable (fun n => n + 1) := ⟨kSucc, computes_kSucc⟩
private lemma computable_unpair1 : Computable unpair1 := ⟨kLeft, computes_kLeft⟩
private lemma computable_unpair2 : Computable unpair2 := ⟨kRight, computes_kRight⟩
private lemma computable_id : Computable (fun n => n) := ⟨kId, computes_kId⟩
private lemma computable_const (c : Nat) : Computable (fun _ => c) := ⟨kConst c, computes_kConst c⟩

private lemma computable_pair {f₁ f₂} (h1 : Computable f₁) (h2 : Computable f₂) :
    Computable (fun n => pair (f₁ n) (f₂ n)) := by
  rcases h1 with ⟨e₁, h1⟩; rcases h2 with ⟨e₂, h2⟩
  exact ⟨kPair e₁ e₂, computes_kPair h1 h2⟩

private lemma computable_comp {f₁ f₂} (h1 : Computable f₁) (h2 : Computable f₂) :
    Computable (fun n => f₁ (f₂ n)) := by
  rcases h1 with ⟨e₁, h1⟩; rcases h2 with ⟨e₂, h2⟩
  exact ⟨kComp e₁ e₂, computes_kComp h1 h2⟩

private lemma computable_prec {f₁ f₂} (h1 : Computable f₁) (h2 : Computable f₂) :
    Computable (fun z => Nat.rec (f₁ (unpair1 z)) (fun y' r => f₂ (pair (unpair1 z) (pair y' r))) (unpair2 z)) := by
  rcases h1 with ⟨e₁, h1⟩; rcases h2 with ⟨e₂, h2⟩
  exact ⟨kPrec e₁ e₂, computes_kPrec h1 h2⟩

private lemma computable_ifZero {fc ft fe} (hc : Computable fc) (ht : Computable ft) (he : Computable fe) :
    Computable (fun n => if fc n = 0 then ft n else fe n) := by
  rcases hc with ⟨ec, hc⟩; rcases ht with ⟨et, ht⟩; rcases he with ⟨ee, he⟩
  exact ⟨kIfZero ec et ee, computes_kIfZero hc ht he⟩

private lemma computable_kPred : Computable Nat.pred := by
  have h := computable_comp
    (computable_prec computable_zero (computable_comp computable_unpair1 computable_unpair2))
    (computable_pair computable_zero computable_id)
  refine computable_congr h fun n => ?_
  rw [unpair1_pair, unpair2_pair]
  cases n with
  | zero => rfl
  | succ n =>
    dsimp only
    rw [unpair2_pair, unpair1_pair]
    rfl

private lemma computable_kSub : Computable (fun z => unpair1 z - unpair2 z) := by
  have h := computable_prec computable_id
    (computable_comp computable_kPred (computable_comp computable_unpair2 computable_unpair2))
  refine computable_congr h fun z => ?_
  simp only [unpair2_pair]
  have hrec : ∀ a b : Nat, Nat.rec (motive := fun _ => Nat) a (fun _ r => Nat.pred r) b = a - b := by
    intro a b
    induction b with
    | zero => rfl
    | succ b ih => dsimp only; rw [ih]; rfl
  exact hrec (unpair1 z) (unpair2 z)

/-! ### Part 3a & 3b: `SelfHalts` separation and refutation of `LEM(0') → bot` -/

private lemma part3a :
    (∃ α, Realizes (fun _ e => SelfHalts e) α (fun _ => 0) (lemFormula 0)) ∧
    ¬ ConstructivelyTrue (fun _ e => SelfHalts e) (fun _ => 0) (lemFormula 0) := by
  constructor
  · exact (realizes_iff_holds (fun _ e => SelfHalts e) (lemFormula 0) (fun _ => 0)).mpr
      (fun n => Classical.em (SelfHalts n))
  · rintro ⟨α, ⟨e₀, he₀⟩, hreal⟩
    have hf : ∀ n, α (pair n 0) = 0 ↔ SelfHalts n := by
      intro n
      have hn := hreal n
      dsimp only [lemFormula, Realizes, k2Slice, consEnv, evalTerm] at hn
      rcases hn with ⟨h0, hs⟩ | ⟨h0, hns⟩
      · exact ⟨fun _ => hs, fun _ => h0⟩
      · exact ⟨fun h => False.elim (h0 h), fun hs => by
          rcases hns (fun _ => 0) hs with ⟨_, _, hbot⟩
          exact False.elim hbot⟩
    -- Diagonal code d = kRfind e_p where e_p computes (pair n k) ↦ if α (pair n 0) = 0 then 1 else 0
    have hex_p : Computable (fun z => if α (pair (unpair1 z) 0) = 0 then 1 else 0) :=
      computable_comp
        (computable_ifZero
          (computable_comp ⟨e₀, he₀⟩ (computable_pair computable_id computable_zero))
          (computable_const 1) computable_zero)
        computable_unpair1
    rcases hex_p with ⟨e_p, hcomp_p⟩
    let d := kRfind e_p
    have hdiag : SelfHalts d ↔ α (pair d 0) ≠ 0 := by
      constructor
      · rintro ⟨s, v, hsv⟩ h0
        have hnone : ∀ s, evalCode s d d = none := by
          intro s
          cases s with
          | zero => rfl
          | succ s =>
            unfold evalCode d kRfind
            rw [unpair1_pair, unpair2_pair]
            dsimp only
            have hrf : ∀ rem k, rfindAux (fun j => evalCode s e_p (pair d j)) rem k = none := by
              intro rem
              induction rem with
              | zero => intro _; rfl
              | succ rem ih =>
                intro k
                unfold rfindAux
                cases hk : evalCode s e_p (pair d k) with
                | none => rfl
                | some u =>
                  rcases hcomp_p (pair d k) with ⟨sp, hsp⟩
                  dsimp only at hsp
                  rw [unpair1_pair, if_pos h0] at hsp
                  have hu : u = 1 := evalCode_det hk hsp
                  subst hu
                  exact ih (k + 1)
            exact hrf (s + 1) 0
        rw [hnone s] at hsv
        cases hsv
      · intro hne
        rcases hcomp_p (pair d 0) with ⟨sp, hsp⟩
        dsimp only at hsp
        rw [unpair1_pair, if_neg hne] at hsp
        refine ⟨sp + 1, 0, ?_⟩
        unfold evalCode
        rw [show unpair1 d = 7 from unpair1_pair 7 e_p, show unpair2 d = e_p from unpair2_pair 7 e_p]
        dsimp only [rfindAux]
        rw [hsp]
        rfl
    have h1 := hf d
    by_cases h0 : α (pair d 0) = 0
    · exact (hdiag.mp (h1.mp h0)) h0
    · exact h0 (h1.mpr (hdiag.mpr h0))

private lemma part3b :
    ¬ ∃ α, Realizes (fun _ e => SelfHalts e) α (fun _ => 0)
      (ArithFormula.imp (lemFormula 0) ArithFormula.bot) := by
  intro h
  have hholds := (realizes_iff_holds (fun _ e => SelfHalts e)
    (ArithFormula.imp (lemFormula 0) ArithFormula.bot) (fun _ => 0)).mp h
  exact hholds (fun n => Classical.em (SelfHalts n))

/-! ### Part 3c: Oracle Excluded-Middle Implication ↔ `K2TuringRed` -/

private def stripPrefix (p d : Nat) : Nat :=
  Nat.rec p (fun _ r => unpair1 r) d

private lemma stripPrefix_succ_left (a b d : Nat) :
    stripPrefix (pair a b) (d + 1) = stripPrefix a d := by
  induction d with
  | zero => unfold stripPrefix; dsimp only; exact unpair1_pair a b
  | succ d ih =>
    change unpair1 (stripPrefix (pair a b) (d + 1)) = unpair1 (stripPrefix a d)
    rw [ih]

private def getPrefix (k p i : Nat) : Nat :=
  Nat.pred (unpair2 (stripPrefix p (k - 1 - i)))

private lemma getPrefix_rawPrefix (χ : Nat → Nat) : ∀ k i, i < k →
    getPrefix k (rawPrefix χ k) i = χ i
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    unfold getPrefix rawPrefix
    by_cases heq : i = k
    · subst heq
      have h0 : i + 1 - 1 - i = 0 := by omega
      rw [h0]
      change (unpair2 (pair (rawPrefix χ i) (χ i + 1))).pred = χ i
      rw [unpair2_pair]
      rfl
    · have hlt : i < k := by omega
      have hsub : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [hsub, stripPrefix_succ_left]
      exact getPrefix_rawPrefix χ k i hlt

private lemma computable_kStrip : Computable (fun z => stripPrefix (unpair1 z) (unpair2 z)) := by
  have h := computable_prec computable_id
    (computable_comp computable_unpair1 (computable_comp computable_unpair2 computable_unpair2))
  refine computable_congr h fun z => ?_
  simp only [unpair2_pair]
  rfl

-- Input: pair k (pair p i) ↦ getPrefix k p i
private lemma computable_kGetPrefix :
    Computable (fun z => getPrefix (unpair1 z) (unpair1 (unpair2 z)) (unpair2 (unpair2 z))) := by
  have h1 := computable_comp computable_kSub
    (computable_pair (computable_comp computable_kPred computable_unpair1)
      (computable_comp computable_unpair2 computable_unpair2))
  have h2 := computable_comp computable_kStrip
    (computable_pair (computable_comp computable_unpair1 computable_unpair2) h1)
  have h3 := computable_comp computable_kPred (computable_comp computable_unpair2 h2)
  refine computable_congr h3 fun z => ?_
  simp only [unpair1_pair, unpair2_pair]
  rfl

private def liftPrefixAux (k p : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => pair (liftPrefixAux k p j) (getPrefix k p (unpair1 j) + 1)

private lemma liftPrefixAux_rawPrefix (χ : Nat → Nat) (k : Nat) : ∀ j, j ≤ k →
    liftPrefixAux k (rawPrefix χ k) j = rawPrefix (fun z => χ (unpair1 z)) j
  | 0, _ => rfl
  | j + 1, hj => by
    change pair (liftPrefixAux k (rawPrefix χ k) j) (getPrefix k (rawPrefix χ k) (unpair1 j) + 1) =
      pair (rawPrefix (fun z => χ (unpair1 z)) j) (χ (unpair1 j) + 1)
    rw [liftPrefixAux_rawPrefix χ k j (by omega)]
    have hlt : unpair1 j < k := Nat.lt_of_le_of_lt (unpair1_le j) (by omega)
    rw [getPrefix_rawPrefix χ k (unpair1 j) hlt]

-- Input: pair (pair k p) j ↦ liftPrefixAux k p j
private lemma computable_kLiftPrefixAux :
    Computable (fun z => liftPrefixAux (unpair1 (unpair1 z)) (unpair2 (unpair1 z)) (unpair2 z)) := by
  have hstep := computable_pair (computable_comp computable_unpair2 computable_unpair2)
    (computable_comp computable_succ (computable_comp computable_kGetPrefix
      (computable_pair (computable_comp computable_unpair1 computable_unpair1)
        (computable_pair (computable_comp computable_unpair2 computable_unpair1)
          (computable_comp computable_unpair1 (computable_comp computable_unpair1 computable_unpair2))))))
  have hprec := computable_prec computable_zero hstep
  refine computable_congr hprec fun z => ?_
  simp only [unpair1_pair, unpair2_pair]
  have hrec : ∀ kp j, Nat.rec 0 (fun j' acc =>
      pair acc (getPrefix (unpair1 kp) (unpair2 kp) (unpair1 j') + 1)) j =
      liftPrefixAux (unpair1 kp) (unpair2 kp) j := by
    intro kp j
    induction j with
    | zero => rfl
    | succ j ih => dsimp only; rw [ih]; rfl
  exact hrec (unpair1 z) (unpair2 z)

private def projPrefixAux (k p : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => pair (projPrefixAux k p j) (getPrefix k p (pair j 0) + 1)

private lemma pair_zero_strict_mono {i j : Nat} (h : i < j) : pair i 0 < pair j 0 := by
  have h1 := two_mul_pair i 0
  have h2 := two_mul_pair j 0
  simp only [Nat.add_zero, Nat.mul_zero] at h1 h2
  have h3 : i * (i + 1) < j * (j + 1) := by
    have : i * (i + 1) ≤ (j - 1) * j := Nat.mul_le_mul (by omega) (by omega)
    have : (j - 1) * j < j * (j + 1) := by
      have hj : 0 < j := by omega
      have hmul : (j - 1) * j + 2 * j = j * (j + 1) := by
        cases j with
        | zero => omega
        | succ j' => simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    omega
  omega

private lemma projPrefixAux_rawPrefix (β : Nat → Nat) (k : Nat) : ∀ j, pair j 0 ≤ k →
    projPrefixAux k (rawPrefix β k) j = rawPrefix (fun n => β (pair n 0)) j
  | 0, _ => rfl
  | j + 1, hj => by
    change pair (projPrefixAux k (rawPrefix β k) j) (getPrefix k (rawPrefix β k) (pair j 0) + 1) =
      pair (rawPrefix (fun n => β (pair n 0)) j) (β (pair j 0) + 1)
    have hlt : pair j 0 < pair (j + 1) 0 := pair_zero_strict_mono (by omega)
    rw [projPrefixAux_rawPrefix β k j (by omega)]
    rw [getPrefix_rawPrefix β k (pair j 0) (by omega)]

-- Input: pair (pair k p) j ↦ projPrefixAux k p j
private lemma computable_kProjPrefixAux :
    Computable (fun z => projPrefixAux (unpair1 (unpair1 z)) (unpair2 (unpair1 z)) (unpair2 z)) := by
  have hstep := computable_pair (computable_comp computable_unpair2 computable_unpair2)
    (computable_comp computable_succ (computable_comp computable_kGetPrefix
      (computable_pair (computable_comp computable_unpair1 computable_unpair1)
        (computable_pair (computable_comp computable_unpair2 computable_unpair1)
          (computable_pair (computable_comp computable_unpair1 computable_unpair2) computable_zero)))))
  have hprec := computable_prec computable_zero hstep
  refine computable_congr hprec fun z => ?_
  simp only [unpair1_pair, unpair2_pair]
  have hrec : ∀ kp j, Nat.rec 0 (fun j' acc =>
      pair acc (getPrefix (unpair1 kp) (unpair2 kp) (pair j' 0) + 1)) j =
      projPrefixAux (unpair1 kp) (unpair2 kp) j := by
    intro kp j
    induction j with
    | zero => rfl
    | succ j ih => dsimp only; rw [ih]; rfl
  exact hrec (unpair1 z) (unpair2 z)

private lemma realizes_lem_iff (O : Nat → Nat → Prop) (i : Nat) (β : Nat → Nat) :
    Realizes O β (fun _ => 0) (lemFormula i) ↔ ∀ n, β (pair n 0) = 0 ↔ O i n := by
  constructor
  · intro h n
    have hn := h n
    dsimp only [lemFormula, Realizes, k2Slice, consEnv, evalTerm] at hn
    rcases hn with ⟨h0, ho⟩ | ⟨h0, hno⟩
    · exact ⟨fun _ => ho, fun _ => h0⟩
    · exact ⟨fun heq => False.elim (h0 heq), fun ho => by
        rcases hno (fun _ => 0) ho with ⟨_, _, hbot⟩
        exact False.elim hbot⟩
  · intro h n
    dsimp only [lemFormula, Realizes, k2Slice, consEnv, evalTerm]
    by_cases h0 : β (pair n 0) = 0
    · exact Or.inl ⟨h0, (h n).mp h0⟩
    · exact Or.inr ⟨h0, fun _ ho => False.elim (h0 ((h n).mpr ho))⟩

private lemma part3c (P Q : Nat → Prop) :
    ConstructivelyTrue (fun i n => if i = 0 then P n else Q n) (fun _ => 0)
      (ArithFormula.imp (lemFormula 0) (lemFormula 1)) ↔ K2TuringRed Q P := by
  let O : Nat → Nat → Prop := fun i n => if i = 0 then P n else Q n
  constructor
  · rintro ⟨α, ⟨eα, heα⟩, hreal⟩
    let α' : Nat → Nat := fun z =>
      α (pair (pair (unpair1 z) 0) (pair (unpair1 (unpair2 z)) (liftPrefixAux (unpair1 (unpair2 z)) (unpair2 (unpair2 z)) (unpair1 (unpair2 z)))))
    have hcomp : Computable α' := by
      have hcomp' := computable_comp ⟨eα, heα⟩
        (computable_pair (computable_pair computable_unpair1 computable_zero)
          (computable_pair (computable_comp computable_unpair1 computable_unpair2)
            (computable_comp computable_kLiftPrefixAux
              (computable_pair computable_unpair2 (computable_comp computable_unpair1 computable_unpair2)))))
      refine computable_congr hcomp' fun z => ?_
      dsimp only [α']
      simp only [unpair1_pair, unpair2_pair]
    refine ⟨α', hcomp, fun χ hχ => ?_⟩
    let β : Nat → Nat := fun z => χ (unpair1 z)
    have hβ : Realizes O β (fun _ => 0) (lemFormula 0) := by
      rw [realizes_lem_iff]
      intro n
      dsimp only [β, O]
      rw [unpair1_pair]
      exact hχ n
    rcases hreal β hβ with ⟨γ_lem, happ, hγ_lem⟩
    refine ⟨fun m => γ_lem (pair m 0), ?_, ?_⟩
    · intro m
      rcases happ (pair m 0) with ⟨k, hlt, heq⟩
      refine ⟨k, fun j hj => ?_, ?_⟩
      · dsimp only [α']
        simp only [unpair1_pair, unpair2_pair]
        rw [liftPrefixAux_rawPrefix χ j j (Nat.le_refl j)]
        exact hlt j hj
      · dsimp only [α']
        simp only [unpair1_pair, unpair2_pair]
        rw [liftPrefixAux_rawPrefix χ k k (Nat.le_refl k)]
        exact heq
    · rw [realizes_lem_iff] at hγ_lem
      intro m
      exact hγ_lem m
  · rintro ⟨α', ⟨eα', heα'⟩, hred⟩
    let α : Nat → Nat := fun z =>
      if unpair2 (unpair1 z) = 0 then
        if unpair2 (unpair1 (unpair2 z)) = 0 then
          α' (pair (unpair1 (unpair1 z))
            (pair (unpair1 (unpair1 (unpair2 z)))
              (projPrefixAux (unpair1 (unpair2 z)) (unpair2 (unpair2 z)) (unpair1 (unpair1 (unpair2 z))))))
        else 0
      else 1
    have hcomp : Computable α := by
      have h_in := computable_comp ⟨eα', heα'⟩
        (computable_pair (computable_comp computable_unpair1 computable_unpair1)
          (computable_pair (computable_comp computable_unpair1 (computable_comp computable_unpair1 computable_unpair2))
            (computable_comp computable_kProjPrefixAux
              (computable_pair computable_unpair2 (computable_comp computable_unpair1 (computable_comp computable_unpair1 computable_unpair2))))))
      have h_mid := computable_ifZero (computable_comp computable_unpair2 (computable_comp computable_unpair1 computable_unpair2))
        h_in computable_zero
      have h_out := computable_ifZero (computable_comp computable_unpair2 computable_unpair1) h_mid (computable_const 1)
      refine computable_congr h_out fun z => ?_
      dsimp only [α]
      simp only [unpair1_pair, unpair2_pair]
    refine ⟨α, hcomp, fun β hβ => ?_⟩
    rw [realizes_lem_iff] at hβ
    let χ : Nat → Nat := fun n => β (pair n 0)
    rcases hred χ hβ with ⟨γ, happ, hγ⟩
    let γ_lem : Nat → Nat := fun z => if unpair2 z = 0 then γ (unpair1 z) else 0
    refine ⟨γ_lem, ?_, ?_⟩
    · intro z
      by_cases hz : unpair2 z = 0
      · rcases happ (unpair1 z) with ⟨j₀, hlt, heq⟩
        refine ⟨pair j₀ 0, fun k hk => ?_, ?_⟩
        · dsimp only [α]
          simp only [unpair1_pair, unpair2_pair]
          rw [if_pos hz]
          by_cases hk0 : unpair2 k = 0
          · rw [if_pos hk0]
            have hk_eq : pair (unpair1 k) 0 = k := by
              have := pair_unpair k; rw [hk0] at this; exact this
            have hjlt : unpair1 k < j₀ := by
              cases Nat.lt_or_ge (unpair1 k) j₀ with
              | inl h => exact h
              | inr hle =>
                cases Nat.eq_or_lt_of_le hle with
                | inl heq' => rw [heq', hk_eq] at hk; omega
                | inr hlt' =>
                  have := pair_zero_strict_mono hlt'
                  rw [hk_eq] at this; omega
            rw [projPrefixAux_rawPrefix β k (unpair1 k) (by rw [hk_eq]; exact Nat.le_refl k)]
            exact hlt (unpair1 k) hjlt
          · rw [if_neg hk0]
        · dsimp only [α, γ_lem]
          simp only [unpair1_pair, unpair2_pair]
          rw [if_pos hz, if_pos hz, if_pos trivial]
          rw [projPrefixAux_rawPrefix β (pair j₀ 0) j₀ (Nat.le_refl _)]
          exact heq
      · refine ⟨0, fun j hj => by omega, ?_⟩
        dsimp only [α, γ_lem]
        simp only [unpair1_pair, unpair2_pair]
        rw [if_neg hz, if_neg hz]
    · refine (realizes_lem_iff _ 1 γ_lem).mpr fun m => ?_
      dsimp only [γ_lem]
      rw [unpair2_pair, if_pos rfl, unpair1_pair]
      exact hγ m

/-! ### Section 5: Part 4 — Syntactic Reduction `ctToSO : CT ≤_m Th(N_2)` -/

private lemma evalSOTerm_soNat (F : Nat → Nat → Nat) (ρ : Nat → Nat) (n : Nat) :
    evalSOTerm F ρ (soNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private lemma evalSOTerm_liftSOTermN (F : Nat → Nat → Nat) :
    ∀ (t : SOTerm) (d : Nat) (ρ ρ' : Nat → Nat),
      (∀ i, ρ' (i + d) = ρ i) →
      evalSOTerm F ρ' (liftSOTermN d t) = evalSOTerm F ρ t
  | .nvar i, d, ρ, ρ', h => h i
  | .zero, _, _, _, _ => rfl
  | .succ t, d, ρ, ρ', h => congrArg Nat.succ (evalSOTerm_liftSOTermN F t d ρ ρ' h)
  | .add s t, d, ρ, ρ', h => by
    unfold liftSOTermN evalSOTerm
    rw [evalSOTerm_liftSOTermN F s d ρ ρ' h, evalSOTerm_liftSOTermN F t d ρ ρ' h]
  | .mul s t, d, ρ, ρ', h => by
    unfold liftSOTermN evalSOTerm
    rw [evalSOTerm_liftSOTermN F s d ρ ρ' h, evalSOTerm_liftSOTermN F t d ρ ρ' h]
  | .fapp fv t, d, ρ, ρ', h => by
    unfold liftSOTermN evalSOTerm
    rw [evalSOTerm_liftSOTermN F t d ρ ρ' h]

private lemma soLt_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (a b : SOTerm) :
    SOHolds F ρ (soLt a b) ↔ evalSOTerm F ρ a < evalSOTerm F ρ b := by
  unfold soLt SOHolds
  constructor
  · rintro ⟨d, hd⟩
    dsimp only [SOHolds, evalSOTerm, consEnv] at hd
    rw [evalSOTerm_liftSOTermN F a 1 ρ (consEnv d ρ) (fun _ => rfl),
        evalSOTerm_liftSOTermN F b 1 ρ (consEnv d ρ) (fun _ => rfl)] at hd
    omega
  · intro h
    refine ⟨evalSOTerm F ρ b - evalSOTerm F ρ a - 1, ?_⟩
    dsimp only [SOHolds, evalSOTerm, consEnv]
    rw [evalSOTerm_liftSOTermN F a 1 ρ _ (fun _ => rfl),
        evalSOTerm_liftSOTermN F b 1 ρ _ (fun _ => rfl)]
    omega

private lemma soPairEq_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (a b p : SOTerm) :
    SOHolds F ρ (soPairEq a b p) ↔ evalSOTerm F ρ p = pair (evalSOTerm F ρ a) (evalSOTerm F ρ b) := by
  unfold soPairEq SOHolds
  dsimp only [evalSOTerm, soNat]
  exact pair_eq_iff (evalSOTerm F ρ a) (evalSOTerm F ρ b) (evalSOTerm F ρ p)

private lemma soTabEq_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (ft : Nat) (s e n val : SOTerm) :
    SOHolds F ρ (soTabEq ft s e n val) ↔
      F ft (pair (evalSOTerm F ρ s) (pair (evalSOTerm F ρ e) (evalSOTerm F ρ n))) = evalSOTerm F ρ val := by
  unfold soTabEq SOHolds
  constructor
  · rintro ⟨p1, p2, hp1, hp2, hval⟩
    rw [soPairEq_iff] at hp1 hp2
    dsimp only [SOHolds, evalSOTerm, consEnv] at hp1 hp2 hval
    rw [evalSOTerm_liftSOTermN F e 2 ρ _ (fun _ => rfl),
        evalSOTerm_liftSOTermN F n 2 ρ _ (fun _ => rfl)] at hp1
    rw [evalSOTerm_liftSOTermN F s 2 ρ _ (fun _ => rfl)] at hp2
    rw [evalSOTerm_liftSOTermN F val 2 ρ _ (fun _ => rfl)] at hval
    rw [hp2, hp1] at hval
    exact hval
  · intro h
    refine ⟨pair (evalSOTerm F ρ e) (evalSOTerm F ρ n),
      pair (evalSOTerm F ρ s) (pair (evalSOTerm F ρ e) (evalSOTerm F ρ n)), ?_, ?_, ?_⟩
    · rw [soPairEq_iff]
      dsimp only [evalSOTerm, consEnv]
      rw [evalSOTerm_liftSOTermN F e 2 ρ _ (fun _ => rfl),
          evalSOTerm_liftSOTermN F n 2 ρ _ (fun _ => rfl)]
    · rw [soPairEq_iff]
      dsimp only [evalSOTerm, consEnv]
      rw [evalSOTerm_liftSOTermN F s 2 ρ _ (fun _ => rfl)]
    · dsimp only [SOHolds, evalSOTerm, consEnv]
      rw [evalSOTerm_liftSOTermN F val 2 ρ _ (fun _ => rfl)]
      exact h

private lemma soK2App_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (fa fb fg : Nat) :
    SOHolds F ρ (soK2App fa fb fg) ↔ K2App (F fa) (F fb) (F fg) := by
  unfold soK2App K2App
  constructor
  · intro h n
    rcases h n with ⟨pref, hpref0, hprefS, k, hlt, p1, p2, hp1, hp2, heq⟩
    have hpref_eq : ∀ j, pref j = rawPrefix (F fb) j := by
      intro j
      induction j with
      | zero => exact hpref0
      | succ j ih =>
        have hs := hprefS j
        rw [soPairEq_iff] at hs
        dsimp only [evalSOTerm, consEnv, consFEnv] at hs
        rw [ih] at hs
        exact hs
    refine ⟨k, fun j hj => ?_, ?_⟩
    · rcases hlt j ((soLt_iff _ _ _ _).mpr hj) with ⟨q1, q2, hq1, hq2, hq0⟩
      rw [soPairEq_iff] at hq1 hq2
      dsimp only [evalSOTerm, consEnv, consFEnv] at hq1 hq2 hq0
      rw [hq2, hq1, hpref_eq j] at hq0
      exact hq0
    · rw [soPairEq_iff] at hp1 hp2
      dsimp only [evalSOTerm, consEnv, consFEnv] at hp1 hp2 heq
      rw [hp2, hp1, hpref_eq k] at heq
      exact heq
  · intro h n
    rcases h n with ⟨k, hlt, heq⟩
    refine ⟨rawPrefix (F fb), rfl, fun j => ?_, k, fun j hj => ?_,
      pair k (rawPrefix (F fb) k), pair n (pair k (rawPrefix (F fb) k)), ?_, ?_, ?_⟩
    · rw [soPairEq_iff]; rfl
    · rw [soLt_iff] at hj
      dsimp only [evalSOTerm, consEnv] at hj
      refine ⟨pair j (rawPrefix (F fb) j), pair n (pair j (rawPrefix (F fb) j)), ?_, ?_, ?_⟩
      · rw [soPairEq_iff]; rfl
      · rw [soPairEq_iff]; rfl
      · exact hlt j hj
    · rw [soPairEq_iff]; rfl
    · rw [soPairEq_iff]; rfl
    · exact heq

private lemma evalSOTerm_soArithTerm (F : Nat → Nat → Nat) (ρ : Nat → Nat) (t : ArithTerm) :
    evalSOTerm F ρ (soArithTerm t) = evalTerm ρ t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih
  | add s t ihs iht => unfold soArithTerm evalSOTerm evalTerm; rw [ihs, iht]
  | mul s t ihs iht => unfold soArithTerm evalSOTerm evalTerm; rw [ihs, iht]

private lemma soRealizes_iff (φ : ArithFormula) (hφ : PureArith φ) :
    ∀ (F : Nat → Nat → Nat) (ρ : Nat → Nat) (fa : Nat),
      SOHolds F ρ (soRealizes fa φ) ↔ Realizes (fun _ _ => False) (F fa) ρ φ := by
  induction φ with
  | eq s t =>
    intro F ρ fa
    unfold soRealizes SOHolds Realizes
    rw [evalSOTerm_soArithTerm, evalSOTerm_soArithTerm]
  | bot =>
    intro _ _ _; exact Iff.rfl
  | pred _ _ =>
    exact False.elim hφ
  | conj φ ψ ihφ ihψ =>
    intro F ρ fa
    unfold soRealizes SOHolds Realizes
    constructor
    · rintro ⟨f1, f2, hf1, hf2, h1, h2⟩
      have h1' : f1 = k2Fst (F fa) := funext fun n => hf1 n
      have h2' : f2 = k2Snd (F fa) := funext fun n => hf2 n
      have r1 := (ihφ hφ.1 (consFEnv f2 (consFEnv f1 F)) ρ 1).mp h1
      have r2 := (ihψ hφ.2 (consFEnv f2 (consFEnv f1 F)) ρ 0).mp h2
      dsimp only [consFEnv] at r1 r2
      rw [h1'] at r1; rw [h2'] at r2
      exact ⟨r1, r2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨k2Fst (F fa), k2Snd (F fa), fun _ => rfl, fun _ => rfl, ?_, ?_⟩
      · exact (ihφ hφ.1 _ ρ 1).mpr h1
      · exact (ihψ hφ.2 _ ρ 0).mpr h2
  | disj φ ψ ihφ ihψ =>
    intro F ρ fa
    unfold soRealizes SOHolds Realizes
    constructor
    · rintro ⟨tl, htl, ⟨h0, h1⟩ | ⟨h0, h2⟩⟩
      · have htl' : tl = k2Tail (F fa) := funext fun n => htl n
        have r1 := (ihφ hφ.1 (consFEnv tl F) ρ 0).mp h1
        dsimp only [consFEnv] at r1; rw [htl'] at r1
        exact Or.inl ⟨h0, r1⟩
      · have htl' : tl = k2Tail (F fa) := funext fun n => htl n
        have r2 := (ihψ hφ.2 (consFEnv tl F) ρ 0).mp h2
        dsimp only [consFEnv] at r2; rw [htl'] at r2
        exact Or.inr ⟨h0, r2⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h2⟩)
      · exact ⟨k2Tail (F fa), fun _ => rfl, Or.inl ⟨h0, (ihφ hφ.1 _ ρ 0).mpr h1⟩⟩
      · exact ⟨k2Tail (F fa), fun _ => rfl, Or.inr ⟨h0, (ihψ hφ.2 _ ρ 0).mpr h2⟩⟩
  | imp φ ψ ihφ ihψ =>
    intro F ρ fa
    unfold soRealizes SOHolds Realizes
    constructor
    · intro h β hβ
      rcases h β ((ihφ hφ.1 (consFEnv β F) ρ 0).mpr hβ) with ⟨γ, happ, hγ⟩
      rw [soK2App_iff] at happ
      exact ⟨γ, happ, (ihψ hφ.2 (consFEnv γ (consFEnv β F)) ρ 0).mp hγ⟩
    · intro h β hβ
      rcases h β ((ihφ hφ.1 (consFEnv β F) ρ 0).mp hβ) with ⟨γ, happ, hγ⟩
      refine ⟨γ, ?_, (ihψ hφ.2 (consFEnv γ (consFEnv β F)) ρ 0).mpr hγ⟩
      rw [soK2App_iff]; exact happ
  | all φ ihφ =>
    intro F ρ fa
    unfold soRealizes SOHolds Realizes
    constructor
    · intro h n
      rcases h n with ⟨sl, hsl, h1⟩
      have hsl' : sl = k2Slice (F fa) n := by
        funext m
        rcases hsl m with ⟨p, hp, heq⟩
        rw [soPairEq_iff] at hp
        dsimp only [evalSOTerm, consEnv, consFEnv] at hp heq
        rw [hp] at heq
        exact heq
      have r1 := (ihφ hφ (consFEnv sl F) (consEnv n ρ) 0).mp h1
      dsimp only [consFEnv] at r1; rw [hsl'] at r1
      exact r1
    · intro h n
      refine ⟨k2Slice (F fa) n, fun m => ⟨pair n m, ?_, rfl⟩, (ihφ hφ _ (consEnv n ρ) 0).mpr (h n)⟩
      rw [soPairEq_iff]; rfl
  | ex φ ihφ =>
    intro F ρ fa
    unfold soRealizes SOHolds Realizes
    constructor
    · rintro ⟨w, hw, tl, htl, h1⟩
      have htl' : tl = k2Tail (F fa) := funext fun n => htl n
      have r1 := (ihφ hφ (consFEnv tl F) (consEnv w ρ) 0).mp h1
      dsimp only [consFEnv] at r1
      dsimp only [SOHolds, evalSOTerm, consEnv] at hw
      rw [htl', hw] at r1
      exact r1
    · intro h
      exact ⟨F fa 0, rfl, k2Tail (F fa), fun _ => rfl, (ihφ hφ _ (consEnv (F fa 0) ρ) 0).mpr h⟩

private def encodeOpt : Option Nat → Nat
  | none => 0
  | some v => v + 1

private lemma rfindAux_some_iff (f : Nat → Option Nat) :
    ∀ (rem k v : Nat),
      rfindAux f rem k = some v ↔
        (k ≤ v ∧ v < k + rem ∧ f v = some 0 ∧ ∀ j, k ≤ j → j < v → ∃ u, f j = some (u + 1))
  | 0, k, v => by
    unfold rfindAux
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _⟩; omega
  | rem + 1, k, v => by
    unfold rfindAux
    cases hk : f k with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨h1, _, hfv, hlt⟩
        by_cases heq : k = v
        · subst heq; rw [hk] at hfv; cases hfv
        · rcases hlt k (Nat.le_refl k) (by omega) with ⟨u, hu⟩
          rw [hk] at hu; cases hu
    | some u =>
      cases u with
      | zero =>
        constructor
        · intro h
          have hv : k = v := Option.some.inj h
          subst hv
          exact ⟨Nat.le_refl k, by omega, hk, fun j h1 h2 => by omega⟩
        · rintro ⟨h1, _, _, hlt⟩
          by_cases heq : k = v
          · subst heq; rfl
          · rcases hlt k (Nat.le_refl k) (by omega) with ⟨u, hu⟩
            rw [hk] at hu; cases Option.some.inj hu
      | succ u =>
        rw [rfindAux_some_iff f rem (k + 1) v]
        constructor
        · rintro ⟨h1, h2, hfv, hlt⟩
          refine ⟨by omega, by omega, hfv, fun j hj1 hj2 => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact ⟨u, hk⟩
          · exact hlt j (by omega) hj2
        · rintro ⟨h1, h2, hfv, hlt⟩
          have hne : k ≠ v := by
            intro heq; subst heq; rw [hk] at hfv; cases Option.some.inj hfv
          exact ⟨by omega, by omega, hfv, fun j hj1 hj2 => hlt j (by omega) hj2⟩

private lemma rfindAux_none_iff (f : Nat → Option Nat) :
    ∀ (rem k : Nat),
      rfindAux f rem k = none ↔
        ∀ j, k ≤ j → j < k + rem →
          (∃ i, k ≤ i ∧ i ≤ j ∧ f i = none) ∨ (∃ u, f j = some (u + 1))
  | 0, k => by
    unfold rfindAux
    exact ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | rem + 1, k => by
    unfold rfindAux
    cases hk : f k with
    | none =>
      exact ⟨fun _ j hj1 _ => Or.inl ⟨k, Nat.le_refl k, hj1, hk⟩, fun _ => rfl⟩
    | some u =>
      cases u with
      | zero =>
        constructor
        · intro h; cases h
        · intro h
          rcases h k (Nat.le_refl k) (by omega) with ⟨i, hi1, hi2, hi⟩ | ⟨u, hu⟩
          · have : i = k := by omega
            subst this; rw [hk] at hi; cases hi
          · rw [hk] at hu; cases Option.some.inj hu
      | succ u =>
        rw [rfindAux_none_iff f rem (k + 1)]
        constructor
        · intro h j hj1 hj2
          by_cases hjk : j = k
          · subst hjk; exact Or.inr ⟨u, hk⟩
          · rcases h j (by omega) (by omega) with ⟨i, hi1, hi2, hi⟩ | hu
            · exact Or.inl ⟨i, by omega, hi2, hi⟩
            · exact Or.inr hu
        · intro h j hj1 hj2
          rcases h j (by omega) (by omega) with ⟨i, hi1, hi2, hi⟩ | hu
          · have hne : i ≠ k := by intro heq; subst heq; rw [hk] at hi; cases hi
            exact Or.inl ⟨i, by omega, hi2, hi⟩
          · exact Or.inr hu

private def evalTableFn (z : Nat) : Nat :=
  encodeOpt (evalCode (unpair1 z) (unpair1 (unpair2 z)) (unpair2 (unpair2 z)))

private lemma evalTableFn_spec (s e n : Nat) :
    evalTableFn (pair s (pair e n)) = encodeOpt (evalCode s e n) := by
  unfold evalTableFn
  rw [unpair1_pair, unpair2_pair, unpair1_pair, unpair2_pair]

private lemma soEvalTable_of_eq (F : Nat → Nat → Nat) (ρ : Nat → Nat) (ft : Nat)
    (hT : ∀ s e n, F ft (pair s (pair e n)) = encodeOpt (evalCode s e n)) :
    SOHolds F ρ (soEvalTable ft) := by
  unfold soEvalTable SOHolds
  refine ⟨fun e n => ?_, fun s e n tag p val hpre => ?_⟩
  · rw [soTabEq_iff]
    dsimp only [evalSOTerm, consEnv]
    rw [hT 0 e n]; rfl
  · rcases hpre with ⟨hpair, htab⟩
    rw [soPairEq_iff] at hpair
    rw [soTabEq_iff] at htab
    dsimp only [evalSOTerm, consEnv] at hpair htab
    have htag : unpair1 e = tag := by rw [hpair, unpair1_pair]
    have hp : unpair2 e = p := by rw [hpair, unpair2_pair]
    rw [hT (s + 1) e n] at htab
    have hval : val = encodeOpt (evalCode (s + 1) e n) := htab.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- tag 0
      intro h0
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h0 ⊢
      rw [hval]; unfold evalCode; dsimp only; rw [htag, h0]; rfl
    · -- tag 1
      intro h1
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h1 ⊢
      rw [hval]; unfold evalCode; dsimp only; rw [htag, h1]; rfl
    · -- tag 2
      intro h2
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h2 ⊢
      refine ⟨unpair1 n, unpair2 n, ?_, ?_⟩
      · rw [soPairEq_iff]; dsimp only [evalSOTerm, consEnv]; exact (pair_unpair n).symm
      · rw [hval]; unfold evalCode; dsimp only; rw [htag, h2]; rfl
    · -- tag 3
      intro h3
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h3 ⊢
      refine ⟨unpair1 n, unpair2 n, ?_, ?_⟩
      · rw [soPairEq_iff]; dsimp only [evalSOTerm, consEnv]; exact (pair_unpair n).symm
      · rw [hval]; unfold evalCode; dsimp only; rw [htag, h3]; rfl
    · -- tag 4
      intro h4
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h4 ⊢
      refine ⟨unpair1 p, unpair2 p, encodeOpt (evalCode s (unpair1 p) n), encodeOpt (evalCode s (unpair2 p) n),
        ?_, ?_, ?_, ?_⟩
      · rw [soPairEq_iff]; dsimp only [evalSOTerm, consEnv]; exact (pair_unpair p).symm
      · rw [soTabEq_iff]; dsimp only [evalSOTerm, consEnv]; exact hT s (unpair1 p) n
      · rw [soTabEq_iff]; dsimp only [evalSOTerm, consEnv]; exact hT s (unpair2 p) n
      · cases h1 : evalCode s (unpair1 p) n with
        | none =>
          rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h4, h1]
          exact Or.inl ⟨Or.inl rfl, rfl⟩
        | some v1 =>
          cases h2 : evalCode s (unpair2 p) n with
          | none =>
            rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h4, h1, h2]
            exact Or.inl ⟨Or.inr rfl, rfl⟩
          | some v2 =>
            rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h4, h1, h2]
            exact Or.inr ⟨v1, v2, pair v1 v2, rfl, rfl, (soPairEq_iff _ _ _ _ _).mpr rfl, rfl⟩
    · -- tag 5
      intro h5
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h5 ⊢
      refine ⟨unpair1 p, unpair2 p, encodeOpt (evalCode s (unpair2 p) n), ?_, ?_, ?_⟩
      · rw [soPairEq_iff]; dsimp only [evalSOTerm, consEnv]; exact (pair_unpair p).symm
      · rw [soTabEq_iff]; dsimp only [evalSOTerm, consEnv]; exact hT s (unpair2 p) n
      · cases h2 : evalCode s (unpair2 p) n with
        | none =>
          rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h5, h2]
          exact Or.inl ⟨rfl, rfl⟩
        | some v2 =>
          rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h5, h2]
          refine Or.inr ⟨v2, rfl, ?_⟩
          rw [soTabEq_iff]; dsimp only [evalSOTerm, consEnv]; exact hT s (unpair1 p) v2
    · -- tag 6
      intro h6
      dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at h6 ⊢
      refine ⟨unpair1 p, unpair2 p, unpair1 n, unpair2 n, ?_, ?_, ?_⟩
      · rw [soPairEq_iff]; dsimp only [evalSOTerm, consEnv]; exact (pair_unpair p).symm
      · rw [soPairEq_iff]; dsimp only [evalSOTerm, consEnv]; exact (pair_unpair n).symm
      · cases hy : unpair2 n with
        | zero =>
          rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h6, hy]
          refine Or.inl ⟨rfl, ?_⟩
          rw [soTabEq_iff]; dsimp only [evalSOTerm, consEnv]; exact hT s (unpair1 p) (unpair1 n)
        | succ y0 =>
          refine Or.inr ⟨y0, pair (unpair1 n) y0, encodeOpt (evalCode s e (pair (unpair1 n) y0)),
            rfl, (soPairEq_iff _ _ _ _ _).mpr rfl, (soTabEq_iff _ _ _ _ _ _ _).mpr (hT s e _), ?_⟩
          cases hr : evalCode s e (pair (unpair1 n) y0) with
          | none =>
            have hv0 : val = 0 := by rw [hval]; unfold evalCode; dsimp only; rw [htag, hp, h6, hy]; dsimp only; rw [hr]; rfl
            rw [hv0]; exact Or.inl ⟨rfl, rfl⟩
          | some r =>
            have hvr : val = encodeOpt (evalCode s (unpair2 p) (pair (unpair1 n) (pair y0 r))) := by
              rw [hval]
              let res := evalCode s (unpair2 p) (pair (unpair1 n) (pair y0 r))
              show encodeOpt (evalCode (s + 1) e n) = encodeOpt res
              unfold evalCode; dsimp only; rw [htag, hp, h6, hy]; dsimp only; rw [hr]; rfl
            rw [hvr]
            refine Or.inr ⟨r, pair y0 r, pair (unpair1 n) (pair y0 r), rfl,
              (soPairEq_iff _ _ _ _ _).mpr rfl, (soPairEq_iff _ _ _ _ _).mpr rfl, ?_⟩
            rw [soTabEq_iff]; dsimp only [evalSOTerm, consEnv]; exact hT s (unpair2 p) _
    · -- tag >= 7
      intro h7
      rw [soLt_iff] at h7
      dsimp only [evalSOTerm, consEnv, soNat] at h7
      rw [hval]; unfold evalCode; dsimp only; rw [htag, hp]
      have hge7 : ∃ t', tag = t' + 7 := ⟨tag - 7, by omega⟩
      rcases hge7 with ⟨t', rfl⟩
      cases hrf : rfindAux (fun k => evalCode s p (pair n k)) (s + 1) 0 with
      | some v =>
        rw [rfindAux_some_iff] at hrf
        rcases hrf with ⟨_, hvlt, hfv, hprev⟩
        refine Or.inl ⟨v, rfl, (soLt_iff _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; omega),
          ⟨pair n v, (soPairEq_iff _ _ _ _ _).mpr rfl,
            (soTabEq_iff _ _ _ _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; rw [hT, hfv]; rfl)⟩,
          fun j hj => ?_⟩
        rw [soLt_iff] at hj; dsimp only [evalSOTerm, consEnv] at hj
        rcases hprev j (Nat.zero_le j) hj with ⟨u, hu⟩
        exact ⟨pair n j, u, (soPairEq_iff _ _ _ _ _).mpr rfl,
          (soTabEq_iff _ _ _ _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; rw [hT, hu]; rfl)⟩
      | none =>
        rw [rfindAux_none_iff] at hrf
        refine Or.inr ⟨rfl, fun j hj => ?_⟩
        rw [soLt_iff] at hj; dsimp only [evalSOTerm, consEnv] at hj
        rcases hrf j (Nat.zero_le j) (by omega) with ⟨i, _, hij, hi⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨i, pair n i, (soLt_iff _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; omega),
            (soPairEq_iff _ _ _ _ _).mpr rfl,
            (soTabEq_iff _ _ _ _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; rw [hT, hi]; rfl)⟩
        · exact Or.inr ⟨pair n j, u, (soPairEq_iff _ _ _ _ _).mpr rfl,
            (soTabEq_iff _ _ _ _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; rw [hT, hu]; rfl)⟩

private lemma soEvalTable_unique (F : Nat → Nat → Nat) (ρ : Nat → Nat) (ft : Nat)
    (h : SOHolds F ρ (soEvalTable ft)) :
    ∀ s e n, F ft (pair s (pair e n)) = encodeOpt (evalCode s e n) := by
  rcases h with ⟨hbase, hstep⟩
  intro s
  induction s with
  | zero =>
    intro e n
    have hb := hbase e n
    rw [soTabEq_iff] at hb
    exact hb
  | succ s ih =>
    intro e n
    have hs := hstep s e n (unpair1 e) (unpair2 e) (F ft (pair (s + 1) (pair e n)))
      ⟨(soPairEq_iff _ _ _ _ _).mpr (pair_unpair e).symm, (soTabEq_iff _ _ _ _ _ _ _).mpr rfl⟩
    rcases hs with ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩
    clear hbase hstep
    unfold evalCode; dsimp only
    cases htag : unpair1 e with
    | zero => exact ht0 htag
    | succ t1 =>
      cases t1 with
      | zero => exact ht1 htag
      | succ t2 =>
        cases t2 with
        | zero =>
          rcases ht2 htag with ⟨x, y, hxy, hval⟩
          rw [soPairEq_iff] at hxy; dsimp only [evalSOTerm, consEnv] at hxy hval
          have hx : unpair1 n = x := by rw [hxy, unpair1_pair]
          rw [hx]; exact hval
        | succ t3 =>
          cases t3 with
          | zero =>
            rcases ht3 htag with ⟨x, y, hxy, hval⟩
            rw [soPairEq_iff] at hxy; dsimp only [evalSOTerm, consEnv] at hxy hval
            have hy : unpair2 n = y := by rw [hxy, unpair2_pair]
            rw [hy]; exact hval
          | succ t4 =>
            cases t4 with
            | zero =>
              rcases ht4 htag with ⟨p1, p2, v1, v2, hp, hv1, hv2, hcases⟩
              rw [soPairEq_iff] at hp; rw [soTabEq_iff] at hv1 hv2
              dsimp only [evalSOTerm, consEnv] at hp hv1 hv2
              have hp1 : unpair1 (unpair2 e) = p1 := by rw [hp, unpair1_pair]
              have hp2 : unpair2 (unpair2 e) = p2 := by rw [hp, unpair2_pair]
              rw [hp1, hp2]
              rw [ih p1 n] at hv1; rw [ih p2 n] at hv2
              rcases hcases with ⟨h0 | h0, hval⟩ | ⟨a, b, ab, ha, hb, hab, hval⟩
              · dsimp only [SOHolds, evalSOTerm, consEnv] at h0 hval
                rw [h0] at hv1
                cases hc1 : evalCode s p1 n with
                | none => exact hval
                | some _ => rw [hc1] at hv1; cases hv1
              · dsimp only [SOHolds, evalSOTerm, consEnv] at h0 hval
                rw [h0] at hv2
                cases hc2 : evalCode s p2 n with
                | none =>
                  cases evalCode s p1 n <;> exact hval
                | some _ => rw [hc2] at hv2; cases hv2
              · rw [soPairEq_iff] at hab; dsimp only [SOHolds, evalSOTerm, consEnv] at ha hb hab hval
                rw [ha] at hv1; rw [hb] at hv2
                cases hc1 : evalCode s p1 n with
                | none => rw [hc1] at hv1; cases hv1
                | some u1 =>
                  cases hc2 : evalCode s p2 n with
                  | none => rw [hc2] at hv2; cases hv2
                  | some u2 =>
                    rw [hc1] at hv1; rw [hc2] at hv2
                    have hu1 : u1 = a := Nat.succ.inj hv1
                    have hu2 : u2 = b := Nat.succ.inj hv2
                    subst hu1; subst hu2; rw [hval, hab]; rfl
            | succ t5 =>
              cases t5 with
              | zero =>
                rcases ht5 htag with ⟨p1, p2, v2, hp, hv2, hcases⟩
                clear ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7
                rw [soPairEq_iff] at hp; rw [soTabEq_iff] at hv2
                dsimp only [SOHolds, evalSOTerm, consEnv] at hp hv2
                have hp1 : unpair1 (unpair2 e) = p1 := by rw [hp, unpair1_pair]
                have hp2 : unpair2 (unpair2 e) = p2 := by rw [hp, unpair2_pair]
                rw [hp1, hp2]; rw [ih p2 n] at hv2
                rcases hcases with ⟨h0, hval⟩ | ⟨a, ha, hres⟩
                · dsimp only [SOHolds, evalSOTerm, consEnv] at h0 hval
                  rw [h0] at hv2
                  cases hc2 : evalCode s p2 n with
                  | none => exact hval
                  | some _ => rw [hc2] at hv2; cases hv2
                · rw [soTabEq_iff] at hres; dsimp only [SOHolds, evalSOTerm, consEnv] at ha hres
                  rw [ha] at hv2
                  cases hc2 : evalCode s p2 n with
                  | none => rw [hc2] at hv2; cases hv2
                  | some u2 =>
                    rw [hc2] at hv2
                    have hu2 : u2 = a := Nat.succ.inj hv2
                    subst hu2; rw [ih p1 u2] at hres
                    exact hres.symm
              | succ t6 =>
                cases t6 with
                | zero =>
                  rcases ht6 htag with ⟨p1, p2, x, y, hp, hn, hcases⟩
                  rw [soPairEq_iff] at hp hn; dsimp only [evalSOTerm, consEnv] at hp hn
                  have hp1 : unpair1 (unpair2 e) = p1 := by rw [hp, unpair1_pair]
                  have hp2 : unpair2 (unpair2 e) = p2 := by rw [hp, unpair2_pair]
                  have hx : unpair1 n = x := by rw [hn, unpair1_pair]
                  have hy : unpair2 n = y := by rw [hn, unpair2_pair]
                  rw [hp1, hp2, hx, hy]
                  rcases hcases with ⟨hy0, hres⟩ | ⟨y', xy', rval, hy', hxy', hr, hrcases⟩
                  · rw [soTabEq_iff] at hres; dsimp only [SOHolds, evalSOTerm, consEnv] at hy0 hres
                    rw [hy0]; rw [ih p1 x] at hres; exact hres.symm
                  · rw [soPairEq_iff] at hxy'; rw [soTabEq_iff] at hr
                    dsimp only [SOHolds, evalSOTerm, consEnv] at hy' hxy' hr
                    rw [hxy'] at hr
                    rw [hy']
                    rw [ih e (pair x y')] at hr
                    rcases hrcases with ⟨hr0, hval⟩ | ⟨r, y'r, xy'r, hrr, hy'r, hxy'r, hres⟩
                    · dsimp only [SOHolds, evalSOTerm, consEnv] at hr0 hval
                      rw [hr0] at hr
                      cases hcr : evalCode s e (pair x y') with
                      | none => dsimp only; rw [hcr]; exact hval
                      | some _ => rw [hcr] at hr; cases hr
                    · rw [soPairEq_iff] at hy'r hxy'r; rw [soTabEq_iff] at hres
                      dsimp only [SOHolds, evalSOTerm, consEnv] at hrr hy'r hxy'r hres
                      rw [hrr] at hr
                      cases hcr : evalCode s e (pair x y') with
                      | none => rw [hcr] at hr; cases hr
                      | some r' =>
                        rw [hcr] at hr
                        have hreq : r' = r := Nat.succ.inj hr
                        subst hreq
                        rw [hxy'r, hy'r, ih p2 (pair x (pair y' r'))] at hres
                        dsimp only; rw [hcr]
                        exact hres.symm
                | succ t7 =>
                  have hlt7 : 6 < unpair1 e := by rw [htag]; omega
                  rcases ht7 ((soLt_iff _ _ _ _).mpr hlt7) with
                    ⟨v, hv, hvlt, ⟨pv, hpv, htv⟩, hprev⟩ | ⟨hv0, hall⟩
                  · rw [soLt_iff] at hvlt; rw [soPairEq_iff] at hpv; rw [soTabEq_iff] at htv
                    dsimp only [SOHolds, evalSOTerm, consEnv, soNat] at hv hvlt hpv htv
                    rw [hpv, ih (unpair2 e) (pair n v)] at htv
                    have hfv : evalCode s (unpair2 e) (pair n v) = some 0 := by
                      cases hcv : evalCode s (unpair2 e) (pair n v) with
                      | none => rw [hcv] at htv; cases htv
                      | some u =>
                        rw [hcv] at htv; have : u = 0 := Nat.succ.inj htv; subst this; rfl
                    have hpr : ∀ j, 0 ≤ j → j < v → ∃ u, evalCode s (unpair2 e) (pair n j) = some (u + 1) := by
                      intro j _ hj
                      rcases hprev j ((soLt_iff _ _ _ _).mpr hj) with ⟨pj, u, hpj, htj⟩
                      rw [soPairEq_iff] at hpj; rw [soTabEq_iff] at htj
                      dsimp only [evalSOTerm, consEnv] at hpj htj
                      rw [hpj, ih (unpair2 e) (pair n j)] at htj
                      cases hcj : evalCode s (unpair2 e) (pair n j) with
                      | none => rw [hcj] at htj; cases htj
                      | some w =>
                        rw [hcj] at htj; have : w = u + 1 := Nat.succ.inj htj; subst this; exact ⟨u, rfl⟩
                    have hrf : rfindAux (fun k => evalCode s (unpair2 e) (pair n k)) (s + 1) 0 = some v :=
                      (rfindAux_some_iff _ (s + 1) 0 v).mpr ⟨Nat.zero_le v, by omega, hfv, hpr⟩
                    rw [hrf, hv]; rfl
                  · dsimp only [SOHolds, evalSOTerm, consEnv] at hv0
                    have hrf : rfindAux (fun k => evalCode s (unpair2 e) (pair n k)) (s + 1) 0 = none := by
                      rw [rfindAux_none_iff]
                      intro j _ hj
                      rcases hall j ((soLt_iff _ _ _ _).mpr (by dsimp only [evalSOTerm, consEnv]; omega)) with
                        ⟨i, pi, hilt, hpi, hti⟩ | ⟨pj, u, hpj, htj⟩
                      · rw [soLt_iff] at hilt; rw [soPairEq_iff] at hpi; rw [soTabEq_iff] at hti
                        dsimp only [evalSOTerm, consEnv] at hilt hpi hti
                        rw [hpi, ih (unpair2 e) (pair n i)] at hti
                        refine Or.inl ⟨i, Nat.zero_le i, by omega, ?_⟩
                        cases hci : evalCode s (unpair2 e) (pair n i) with
                        | none => rfl
                        | some _ => rw [hci] at hti; cases hti
                      · rw [soPairEq_iff] at hpj; rw [soTabEq_iff] at htj
                        dsimp only [evalSOTerm, consEnv] at hpj htj
                        rw [hpj, ih (unpair2 e) (pair n j)] at htj
                        cases hcj : evalCode s (unpair2 e) (pair n j) with
                        | none => rw [hcj] at htj; cases htj
                        | some w =>
                          rw [hcj] at htj; have : w = u + 1 := Nat.succ.inj htj; subst this
                          exact Or.inr ⟨u, rfl⟩
                    rw [hrf, hv0]; rfl

private lemma soComputable_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (fa : Nat) :
    SOHolds F ρ (soComputable fa) ↔ Computable (F fa) := by
  unfold soComputable SOHolds Computable
  constructor
  · rintro ⟨T, hT, e, hall⟩
    have hTu := soEvalTable_unique (consFEnv T F) ρ 0 hT
    dsimp only [consFEnv] at hTu
    refine ⟨e, fun n => ?_⟩
    rcases hall n with ⟨s, hs⟩
    rw [soTabEq_iff] at hs
    dsimp only [evalSOTerm, consEnv, consFEnv] at hs
    rw [hTu s e n] at hs
    cases hc : evalCode s e n with
    | none => rw [hc] at hs; cases hs
    | some v =>
      rw [hc] at hs
      have hv : v = F fa n := Nat.succ.inj hs
      subst hv; exact ⟨s, hc⟩
  · rintro ⟨e, he⟩
    refine ⟨evalTableFn, soEvalTable_of_eq (consFEnv evalTableFn F) ρ 0 evalTableFn_spec, e, fun n => ?_⟩
    rcases he n with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [soTabEq_iff]
    dsimp only [evalSOTerm, consEnv, consFEnv]
    rw [evalTableFn_spec, hs]; rfl

private lemma part4 (φ : ArithFormula) (hφ : PureArith φ) :
    ConstructivelyTrue (fun _ _ => False) (fun _ => 0) φ ↔
    SOHolds (fun _ _ => 0) (fun _ => 0) (ctToSO φ) := by
  unfold ConstructivelyTrue ctToSO SOHolds
  constructor
  · rintro ⟨α, hcomp, hreal⟩
    refine ⟨α, ?_, ?_⟩
    · rw [soComputable_iff]; exact hcomp
    · rw [soRealizes_iff φ hφ]; exact hreal
  · rintro ⟨α, hcomp, hreal⟩
    rw [soComputable_iff] at hcomp
    rw [soRealizes_iff φ hφ] at hreal
    exact ⟨α, hcomp, hreal⟩

/-! ### Section 6: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_435746.main :=
  ⟨k2App_det, k2App_cont, realizes_iff_holds, ct_sound, part3a, part3b, part3c, part4⟩
