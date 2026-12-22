import OMAStatements.S_mo_117371

namespace OMA.S_mo_117371.Proof

open OMA.S_mo_117371

/-! ### Part 1: Levy Separation Hierarchy & Ackermann `V_ω` Witness -/

private def filterBits (P : Nat → Bool) (k : Nat) (n : Nat) : Nat :=
  if h : n = 0 then 0
  else (if n % 2 = 1 && P k then 1 else 0) + 2 * filterBits P (k + 1) (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem filterBits_bit (P : Nat → Bool) (k n x : Nat) :
    (filterBits P k n / 2 ^ x) % 2 = 1 ↔ (n / 2 ^ x) % 2 = 1 ∧ P (k + x) = true := by
  induction x generalizing k n with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]
    rw [filterBits]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      cases hpk : P k <;> by_cases hm : n % 2 = 1 <;> simp [hm]
  | succ x ih =>
    have hpow : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hdiv : filterBits P k n / 2 = filterBits P (k + 1) (n / 2) := by
      rw [filterBits]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceDIte, Nat.zero_div]
        rw [filterBits]
        simp
      · simp only [hn, ↓reduceDIte]
        cases hpk : P k <;> by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega
    rw [hdiv, ih (k + 1) (n / 2)]
    have hk : k + 1 + x = k + (x + 1) := by omega
    rw [hk]

private theorem ackermann_sep (P : Nat → Prop) :
    ∀ a : Nat, ∃ s : Nat, ∀ x : Nat,
      ackermannStruct.mem x s ↔ ackermannStruct.mem x a ∧ P x := by
  intro a
  let bP : Nat → Bool := fun x => @decide (P x) (Classical.propDecidable (P x))
  refine ⟨filterBits bP 0 a, fun x => ?_⟩
  change (filterBits bP 0 a / 2 ^ x) % 2 = 1 ↔ (a / 2 ^ x) % 2 = 1 ∧ P x
  rw [filterBits_bit bP 0 a x, Nat.zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩

private theorem part1 :
    (∀ (M : SetStructure) (m n : Nat),
      m ≤ n → SatisfiesSepLevel M n → SatisfiesSepLevel M m) ∧
    (∀ M : SetStructure, SatisfiesFullSep M ↔ ∀ n : Nat, SatisfiesSepLevel M n) ∧
    (∀ (M : SetStructure) (φ : SetFormula),
      HasSetDiff M → SatisfiesSepFor M φ → SatisfiesSepFor M (.imp φ .bot)) ∧
    (∀ (M : SetStructure) (φ ψ : SetFormula),
      HasInter M → SatisfiesSepFor M φ → SatisfiesSepFor M ψ →
      SatisfiesSepFor M (.conj φ ψ)) ∧
    (∀ (φ ψ : SetFormula) (b : Nat),
      IsDelta0 φ → IsDelta0 ψ →
      IsDelta0 (.conj φ ψ) ∧ IsDelta0 (.imp φ ψ) ∧ IsDelta0 (.bAll b φ)) ∧
    (SatisfiesSepLevel ackermannStruct 0 ∧
      HasSetDiff ackermannStruct ∧
      HasInter ackermannStruct) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M m n hmn hn φ hφ
    exact hn φ (Nat.le_trans hφ hmn)
  · intro M
    exact ⟨fun h n φ _ => h φ, fun h φ => h (levyRank φ) φ (Nat.le_refl _)⟩
  · intro M φ hdiff hφ a env
    rcases hφ a env with ⟨s, hs⟩
    rcases hdiff a s with ⟨d, hd⟩
    refine ⟨d, fun x => ?_⟩
    rw [hd, hs]
    exact ⟨fun ⟨ha, hns⟩ => ⟨ha, fun hsat => hns ⟨ha, hsat⟩⟩,
           fun ⟨ha, hnsat⟩ => ⟨ha, fun ⟨_, hsat⟩ => hnsat hsat⟩⟩
  · intro M φ ψ hinter hφ hψ a env
    rcases hφ a env with ⟨s₁, hs₁⟩
    rcases hψ a env with ⟨s₂, hs₂⟩
    rcases hinter s₁ s₂ with ⟨c, hc⟩
    refine ⟨c, fun x => ?_⟩
    rw [hc, hs₁, hs₂]
    exact ⟨fun ⟨⟨ha, h1⟩, ⟨_, h2⟩⟩ => ⟨ha, h1, h2⟩,
           fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h1⟩, ⟨ha, h2⟩⟩⟩
  · intro φ ψ b hφ hψ
    simp only [IsDelta0, levyRank] at hφ hψ ⊢
    rw [hφ, hψ]
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨fun φ _ a env => ackermann_sep (fun x => Sat ackermannStruct (extendEnv x env) φ) a,
            fun a b => ackermann_sep (fun x => ¬ ackermannStruct.mem x b) a,
            fun a b => ackermann_sep (fun x => ackermannStruct.mem x b) a⟩

/-! ### Part 2: Mathias's Non-Standard Cut Separation -/

private theorem part2 :
    (NatStar.isStandard NatStar.zero ∧
      (∀ k : NatStar, NatStar.isStandard k → NatStar.isStandard (NatStar.succ k)) ∧
      (∀ n : Nat, NatStar.isStandard (Sum.inl n)) ∧
      ¬ (∀ k : NatStar, NatStar.isStandard k)) ∧
    ((∀ x : NatStar, ¬ NatStar.lt x x) ∧
      (∀ x y z : NatStar, NatStar.lt x y → NatStar.lt y z → NatStar.lt x z) ∧
      (∀ x y : NatStar, NatStar.isStandard y → NatStar.lt x y → NatStar.isStandard x)) := by
  refine ⟨⟨trivial, ?_, fun _ => trivial, fun h => h (Sum.inr 0)⟩, ⟨?_, ?_, ?_⟩⟩
  · intro k hk
    cases k with
    | inl _ => trivial
    | inr _ => exact False.elim hk
  · intro x hx
    cases x with
    | inl n => exact Nat.lt_irrefl n hx
    | inr m => exact Nat.lt_irrefl m hx
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z
    · exact Nat.lt_trans hxy hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact Nat.lt_trans hxy hyz
  · intro x y hy hxy
    cases x with
    | inl _ => trivial
    | inr _ =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr _ => exact False.elim hy

/-! ### Part 3: Gödel II & Stratified Reflection Tower -/

private theorem imp_refl (T : TheorySystem) (A : T.Sent) : T.Provable (T.imp A A) :=
  T.mp (T.mp (T.s_ax A (T.imp A A) A) (T.k_ax A (T.imp A A))) (T.k_ax A A)

private theorem imp_trans (T : TheorySystem) {A B C : T.Sent}
    (hab : T.Provable (T.imp A B)) (hbc : T.Provable (T.imp B C)) :
    T.Provable (T.imp A C) :=
  T.mp (T.mp (T.s_ax A B C) (T.mp (T.k_ax (T.imp B C) A) hbc)) hab

private theorem godel2 (T : TheorySystem) (P : ProvabilityLogic T)
    (hcons : T.Consistent) : ¬ T.Provable P.Con := by
  intro hcon
  rcases P.diag_neg_box with ⟨G, hG1, hG2⟩
  have h1 : T.Provable (T.imp (P.Box G) (P.Box (T.not (P.Box G)))) :=
    T.mp (P.hbl2 G (T.not (P.Box G))) (P.hbl1 hG1)
  have h2 : T.Provable (T.imp (P.Box (T.not (P.Box G))) (T.imp (P.Box (P.Box G)) (P.Box T.bot))) :=
    P.hbl2 (P.Box G) T.bot
  have h3 : T.Provable (T.imp (P.Box G) (T.imp (P.Box (P.Box G)) (P.Box T.bot))) :=
    imp_trans T h1 h2
  have h4 : T.Provable (T.imp (P.Box G) (P.Box T.bot)) :=
    T.mp (T.mp (T.s_ax (P.Box G) (P.Box (P.Box G)) (P.Box T.bot)) h3) (P.hbl3 G)
  have h5 : T.Provable (T.not (P.Box G)) :=
    imp_trans T h4 hcon
  have hG : T.Provable G := T.mp hG2 h5
  have hBoxG : T.Provable (P.Box G) := P.hbl1 hG
  exact hcons (T.mp h5 hBoxG)

private theorem part3 :
    (∀ (T : TheorySystem) (P : ProvabilityLogic T),
      T.Consistent → ¬ T.Provable P.Con) ∧
    (∀ (W : StratifiedTower), W.UnionConsistent →
      (∀ n : Nat, (W.level n).Consistent) ∧
      (∀ n : Nat, W.Prov (n + 1) (W.hbl n).Con ∧ ¬ W.Prov n (W.hbl n).Con) ∧
      (∀ n : Nat, ∃ φ : W.Sent, W.UnionProv φ ∧ ¬ W.Prov n φ) ∧
      (∀ k : Nat, W.UnionProv (W.hbl k).Con)) := by
  refine ⟨godel2, fun W huc => ?_⟩
  have hlev : ∀ n : Nat, (W.level n).Consistent := fun n hbot => huc ⟨n, hbot⟩
  have hnotcon : ∀ n : Nat, ¬ W.Prov n (W.hbl n).Con := fun n =>
    godel2 (W.level n) (W.hbl n) (hlev n)
  exact ⟨hlev,
         fun n => ⟨W.step_con n, hnotcon n⟩,
         fun n => ⟨(W.hbl n).Con, ⟨n + 1, W.step_con n⟩, hnotcon n⟩,
         fun k => ⟨k + 1, W.step_con k⟩⟩

/-! ### Part 4: Finite-Type Cantor Hierarchy & `Π¹₁`-Ordinal Monotonicity -/

private theorem stage_inj (n : Nat) :
    ∃ f : TypeStage n → TypeStage (n + 1), ∀ x y, f x = f y → x = y := by
  refine ⟨fun x y => x = y, fun x y h => ?_⟩
  have h' : (x = y) = (y = y) := congrFun h y
  exact h'.mpr rfl

private theorem stage_not_surj (n : Nat) :
    ¬ ∃ f : TypeStage n → TypeStage (n + 1), ∀ g, ∃ x, f x = g := by
  rintro ⟨f, hsurj⟩
  let g : TypeStage (n + 1) := fun x => ¬ f x x
  rcases hsurj g with ⟨x, hx⟩
  have hiff : f x x ↔ ¬ f x x := by
    have heq : f x x = g x := congrFun hx x
    exact ⟨fun h => (heq ▸ h : g x), fun h => heq.symm ▸ (h : g x)⟩
  exact (fun h => hiff.mp h h) (hiff.mpr (fun h => hiff.mp h h))

private theorem stage_embed_one : ∀ n : Nat,
    ∃ f : TypeStage 1 → TypeStage (n + 1), ∀ x y, f x = f y → x = y
  | 0 => ⟨id, fun _ _ h => h⟩
  | k + 1 => by
    rcases stage_embed_one k with ⟨f, hf⟩
    rcases stage_inj (k + 1) with ⟨g, hg⟩
    exact ⟨fun x => g (f x), fun x y h => hf x y (hg (f x) (f y) h)⟩

private theorem part4 :
    (∀ n : Nat, ∃ f : TypeStage n → TypeStage (n + 1), ∀ x y, f x = f y → x = y) ∧
    (∀ n : Nat, ¬ ∃ f : TypeStage n → TypeStage (n + 1), ∀ g, ∃ x, f x = g) ∧
    (∀ n : Nat, ∃ f : TypeStage 1 → TypeStage (n + 1), ∀ x y, f x = f y → x = y) ∧
    (∀ (W : StratifiedTower) (wfSent : (Nat → Nat → Prop) → W.Sent)
      (baseWF : (Nat → Nat → Prop) → Prop),
      PTOLe baseWF (fun R => W.Prov 0 (wfSent R)) →
      (∀ m n : Nat, m ≤ n →
        PTOLe (fun R => W.Prov m (wfSent R)) (fun R => W.Prov n (wfSent R))) ∧
      (∀ n : Nat,
        PTOLe baseWF (fun R => W.Prov n (wfSent R)) ∧
        PTOLe (fun R => W.Prov n (wfSent R)) (fun R => W.UnionProv (wfSent R))) ∧
      PTOLe baseWF (fun R => W.UnionProv (wfSent R))) := by
  refine ⟨stage_inj, stage_not_surj, stage_embed_one, fun W wfSent baseWF h0 => ?_⟩
  exact ⟨fun m n hmn R hR => W.mono hmn hR,
         fun n => ⟨fun R hR => W.mono (Nat.zero_le n) (h0 R hR), fun R hR => ⟨n, hR⟩⟩,
         fun R hR => ⟨0, h0 R hR⟩⟩

end OMA.S_mo_117371.Proof

theorem OMA.solution : type_of% @OMA.S_mo_117371.main :=
  ⟨OMA.S_mo_117371.Proof.part1,
   OMA.S_mo_117371.Proof.part2,
   OMA.S_mo_117371.Proof.part3,
   OMA.S_mo_117371.Proof.part4⟩
