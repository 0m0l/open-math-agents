import OMAStatements.S_mo_413658

namespace OMA_mo_413658_Proof

open OMA.S_mo_413658

/-! ### Part 1: AC → PP and PP → DPP -/

theorem ac_implies_pp (M : SetModel) (hAC : SatisfiesAC M) : SatisfiesPP M := by
  intro B A hPart
  rcases hPart with ⟨hB, hDisj, _⟩
  rcases hAC B A hB with ⟨f, hFunc, hChoice⟩
  refine ⟨f, hFunc, ?_⟩
  intro x₁ x₂ y p₁ p₂ hx₁ hx₂ hp₁ hp₂ hop₁ hop₂
  have hy₁ : M.mem y x₁ := hChoice x₁ y p₁ hx₁ hp₁ hop₁
  have hy₂ : M.mem y x₂ := hChoice x₂ y p₂ hx₂ hp₂ hop₂
  exact hDisj x₁ x₂ y hx₁ hx₂ hy₁ hy₂

theorem pp_implies_dpp (M : SetModel) (hPP : SatisfiesPP M) : SatisfiesDPP M := by
  intro _ _ A B _ _ hPart
  exact hPP B A hPart

/-! ### Part 2: Automorphisms fix parameter-free definable sets -/

theorem setAut_inj {M : SetModel} (σ : SetAut M) {x y : M.Carrier}
    (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  simpa [σ.left_inv] using this

theorem envUpdate_comp {M : SetModel} (σ : SetAut M) (env : Nat → M.Carrier)
    (k : Nat) (x : M.Carrier) :
    (fun n => σ.toFun (envUpdate env k x n)) = envUpdate (fun n => σ.toFun (env n)) k (σ.toFun x) := by
  funext n
  unfold envUpdate
  by_cases h : n = k
  · simp [h]
  · simp [h]

theorem satisfies_map_aut {M : SetModel} (σ : SetAut M) :
    ∀ (φ : Formula) (env : Nat → M.Carrier),
      Satisfies M (fun n => σ.toFun (env n)) φ ↔ Satisfies M env φ
  | .eq i j, env => by
      simp only [Satisfies]
      exact ⟨setAut_inj σ, fun h => congrArg σ.toFun h⟩
  | .mem i j, env => by
      simp only [Satisfies]
      exact σ.map_mem (env i) (env j)
  | .neg φ, env => by
      simp only [Satisfies]
      exact not_congr (satisfies_map_aut σ φ env)
  | .and φ ψ, env => by
      simp only [Satisfies]
      exact and_congr (satisfies_map_aut σ φ env) (satisfies_map_aut σ ψ env)
  | .ex k φ, env => by
      simp only [Satisfies]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨σ.invFun y, ?_⟩
        have hcomp : (fun n => σ.toFun (envUpdate env k (σ.invFun y) n)) =
            envUpdate (fun n => σ.toFun (env n)) k y := by
          rw [envUpdate_comp, σ.right_inv]
        rw [← satisfies_map_aut σ φ, hcomp]
        exact hy
      · rintro ⟨x, hx⟩
        refine ⟨σ.toFun x, ?_⟩
        rw [← envUpdate_comp]
        exact (satisfies_map_aut σ φ (envUpdate env k x)).mpr hx

theorem satisfies_eq_of_free {M : SetModel} :
    ∀ (φ : Formula) (env₁ env₂ : Nat → M.Carrier),
      (∀ v, IsFree v φ → env₁ v = env₂ v) →
      (Satisfies M env₁ φ ↔ Satisfies M env₂ φ)
  | .eq i j, env₁, env₂, h => by
      simp only [Satisfies]
      rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | .mem i j, env₁, env₂, h => by
      simp only [Satisfies]
      rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | .neg φ, env₁, env₂, h => by
      simp only [Satisfies]
      exact not_congr (satisfies_eq_of_free φ env₁ env₂ h)
  | .and φ ψ, env₁, env₂, h => by
      simp only [Satisfies]
      exact and_congr
        (satisfies_eq_of_free φ env₁ env₂ (fun v hv => h v (Or.inl hv)))
        (satisfies_eq_of_free ψ env₁ env₂ (fun v hv => h v (Or.inr hv)))
  | .ex k φ, env₁, env₂, h => by
      simp only [Satisfies]
      refine exists_congr fun x => satisfies_eq_of_free φ _ _ ?_
      intro v hv
      unfold envUpdate
      by_cases hvk : v = k
      · simp [hvk]
      · simp [hvk, h v ⟨hvk, hv⟩]

theorem aut_fixes_definable (M : SetModel) (hExt : SatisfiesExtensionality M)
    (σ : SetAut M) (φ : Formula) (a : M.Carrier) (hDef : DefinesSet M φ a) :
    σ.toFun a = a := by
  apply hExt
  intro z
  have h1 : M.mem z (σ.toFun a) ↔ M.mem (σ.invFun z) a := by
    have := σ.map_mem (σ.invFun z) a
    rw [σ.right_inv] at this
    exact this
  rw [h1, hDef.2 (σ.invFun z), hDef.2 z]
  have h2 := satisfies_map_aut σ φ (fun _ => σ.invFun z)
  have h3 : (fun _ : Nat => σ.toFun (σ.invFun z)) = (fun _ : Nat => z) := by
    funext _
    exact σ.right_inv z
  rw [h3] at h2
  exact h2.symm

/-! ### Part 3: Basic Fraenkel Permutation Model of Zermelo Set Theory -/

/-- Bijections of `Nat`. -/
structure Perm where
  toFun : Nat → Nat
  invFun : Nat → Nat
  left_inv : ∀ n, invFun (toFun n) = n
  right_inv : ∀ n, toFun (invFun n) = n

def Perm.id : Perm where
  toFun := fun n => n
  invFun := fun n => n
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def Perm.inv (π : Perm) : Perm where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

def Perm.comp (π₁ π₂ : Perm) : Perm where
  toFun := fun n => π₁.toFun (π₂.toFun n)
  invFun := fun n => π₂.invFun (π₁.invFun n)
  left_inv := fun n => by simp [π₁.left_inv, π₂.left_inv]
  right_inv := fun n => by simp [π₁.right_inv, π₂.right_inv]

def Perm.swap (a b : Nat) : Perm where
  toFun := fun n => if n = a then b else if n = b then a else n
  invFun := fun n => if n = a then b else if n = b then a else n
  left_inv := fun n => by
    by_cases h1 : n = a
    · subst h1
      by_cases h2 : b = n <;> simp [h2]
    · by_cases h2 : n = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  right_inv := fun n => by
    by_cases h1 : n = a
    · subst h1
      by_cases h2 : b = n <;> simp [h2]
    · by_cases h2 : n = b
      · subst h2
        simp [h1]
      · simp [h1, h2]

def Fixes (E : List Nat) (π : Perm) : Prop :=
  ∀ k ∈ E, π.toFun k = k

theorem fixes_inv {E : List Nat} {π : Perm} (h : Fixes E π) : Fixes E π.inv := by
  intro k hk
  have := h k hk
  have := congrArg π.invFun this
  simpa [Perm.inv, π.left_inv] using this.symm

theorem fixes_append_left {E₁ E₂ : List Nat} {π : Perm} (h : Fixes (E₁ ++ E₂) π) :
    Fixes E₁ π :=
  fun k hk => h k (List.mem_append_left E₂ hk)

theorem fixes_append_right {E₁ E₂ : List Nat} {π : Perm} (h : Fixes (E₁ ++ E₂) π) :
    Fixes E₂ π :=
  fun k hk => h k (List.mem_append_right E₁ hk)

theorem fixes_swap {E : List Nat} {a b : Nat} (ha : a ∉ E) (hb : b ∉ E) :
    Fixes E (Perm.swap a b) := by
  intro k hk
  have hka : k ≠ a := fun h => ha (h ▸ hk)
  have hkb : k ≠ b := fun h => hb (h ▸ hk)
  simp [Perm.swap, hka, hkb]

/-! #### Stage 0: Hereditarily finite sets over Quine atoms `Nat` -/

inductive HF : Type
  | atom : Nat → HF
  | set : List HF → HF

def hfSize : HF → Nat
  | .atom _ => 1
  | .set l => 1 + hfListSize l
where
  hfListSize : List HF → Nat
    | [] => 0
    | x :: xs => hfSize x + hfListSize xs

theorem hfSize_lt_set {x : HF} {l : List HF} (h : x ∈ l) : hfSize x < hfSize (.set l) := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      simp only [hfSize, hfSize.hfListSize]
      cases h with
      | head => omega
      | tail _ h' =>
          have := ih h'
          simp only [hfSize] at this
          omega

/-- Extensional equivalence on `HF`, where `atom k` satisfies `z ∈ atom k ↔ z = atom k`. -/
def hfEquiv (x y : HF) : Prop :=
  match x, y with
  | .atom i, .atom j => i = j
  | .atom i, .set l => (∃ w ∈ l, True) ∧ ∀ w, ∀ (_hw : w ∈ l), hfEquiv (.atom i) w
  | .set l, .atom j => (∃ w ∈ l, True) ∧ ∀ w, ∀ (_hw : w ∈ l), hfEquiv w (.atom j)
  | .set l₁, .set l₂ =>
      (∀ w₁, ∀ (_hw₁ : w₁ ∈ l₁), ∃ w₂, ∃ (_hw₂ : w₂ ∈ l₂), hfEquiv w₁ w₂) ∧
      (∀ w₂, ∀ (_hw₂ : w₂ ∈ l₂), ∃ w₁, ∃ (_hw₁ : w₁ ∈ l₁), hfEquiv w₁ w₂)
termination_by hfSize x + hfSize y
decreasing_by
  all_goals
    try (have := hfSize_lt_set _hw; omega)
    try (have h1 := hfSize_lt_set _hw₁; have h2 := hfSize_lt_set _hw₂; omega)

theorem hfEquiv_refl : ∀ x : HF, hfEquiv x x
  | .atom _ => by rw [hfEquiv.eq_def]
  | .set l => by
      rw [hfEquiv.eq_def]
      exact ⟨fun w hw => ⟨w, hw, hfEquiv_refl w⟩, fun w hw => ⟨w, hw, hfEquiv_refl w⟩⟩

theorem hfEquiv_symm : ∀ {x y : HF}, hfEquiv x y → hfEquiv y x
  | .atom i, .atom j, h => by
      rw [hfEquiv.eq_def] at h ⊢; exact h.symm
  | .atom i, .set l, h => by
      rw [hfEquiv.eq_def] at h ⊢
      exact ⟨h.1, fun w hw => hfEquiv_symm (h.2 w hw)⟩
  | .set l, .atom j, h => by
      rw [hfEquiv.eq_def] at h ⊢
      exact ⟨h.1, fun w hw => hfEquiv_symm (h.2 w hw)⟩
  | .set l₁, .set l₂, h => by
      rw [hfEquiv.eq_def] at h ⊢
      exact ⟨fun w₂ hw₂ => let ⟨w₁, hw₁, heq⟩ := h.2 w₂ hw₂; ⟨w₁, hw₁, hfEquiv_symm heq⟩,
             fun w₁ hw₁ => let ⟨w₂, hw₂, heq⟩ := h.1 w₁ hw₁; ⟨w₂, hw₂, hfEquiv_symm heq⟩⟩

theorem hfEquiv_trans : ∀ {x y z : HF}, hfEquiv x y → hfEquiv y z → hfEquiv x z
  | .atom i, .atom j, .atom k, h1, h2 => by
      rw [hfEquiv.eq_def] at h1 h2 ⊢; exact h1.trans h2
  | .atom i, .atom j, .set l, h1, h2 => by
      rw [hfEquiv.eq_def] at h1; subst h1; exact h2
  | .atom i, .set l, .atom k, h1, h2 => by
      rw [hfEquiv.eq_def] at h1 h2
      rcases h1.1 with ⟨w, hw, _⟩
      exact hfEquiv_trans (h1.2 w hw) (h2.2 w hw)
  | .atom i, .set l₁, .set l₂, h1, h2 => by
      rw [hfEquiv.eq_def] at h1 h2 ⊢
      constructor
      · rcases h1.1 with ⟨w₁, hw₁, _⟩
        rcases h2.1 w₁ hw₁ with ⟨w₂, hw₂, _⟩
        exact ⟨w₂, hw₂, trivial⟩
      · intro w₂ hw₂
        rcases h2.2 w₂ hw₂ with ⟨w₁, hw₁, h12⟩
        exact hfEquiv_trans (h1.2 w₁ hw₁) h12
  | .set l, .atom j, .atom k, h1, h2 => by
      rw [hfEquiv.eq_def] at h2; subst h2; exact h1
  | .set l₁, .atom j, .set l₂, h1, h2 => by
      rw [hfEquiv.eq_def] at h1 h2 ⊢
      constructor
      · intro w₁ hw₁
        rcases h2.1 with ⟨w₂, hw₂, _⟩
        exact ⟨w₂, hw₂, hfEquiv_trans (h1.2 w₁ hw₁) (h2.2 w₂ hw₂)⟩
      · intro w₂ hw₂
        rcases h1.1 with ⟨w₁, hw₁, _⟩
        exact ⟨w₁, hw₁, hfEquiv_trans (h1.2 w₁ hw₁) (h2.2 w₂ hw₂)⟩
  | .set l₁, .set l₂, .atom k, h1, h2 => by
      rw [hfEquiv.eq_def] at h1 h2 ⊢
      constructor
      · rcases h2.1 with ⟨w₂, hw₂, _⟩
        rcases h1.2 w₂ hw₂ with ⟨w₁, hw₁, _⟩
        exact ⟨w₁, hw₁, trivial⟩
      · intro w₁ hw₁
        rcases h1.1 w₁ hw₁ with ⟨w₂, hw₂, h12⟩
        exact hfEquiv_trans h12 (h2.2 w₂ hw₂)
  | .set l₁, .set l₂, .set l₃, h1, h2 => by
      rw [hfEquiv.eq_def] at h1 h2 ⊢
      constructor
      · intro w₁ hw₁
        rcases h1.1 w₁ hw₁ with ⟨w₂, hw₂, h12⟩
        rcases h2.1 w₂ hw₂ with ⟨w₃, hw₃, h23⟩
        exact ⟨w₃, hw₃, hfEquiv_trans h12 h23⟩
      · intro w₃ hw₃
        rcases h2.2 w₃ hw₃ with ⟨w₂, hw₂, h23⟩
        rcases h1.2 w₂ hw₂ with ⟨w₁, hw₁, h12⟩
        exact ⟨w₁, hw₁, hfEquiv_trans h12 h23⟩
termination_by x y z => hfSize x + hfSize y + hfSize z
decreasing_by
  all_goals
    try (have := hfSize_lt_set hw; omega)
    try (have h1 := hfSize_lt_set hw₁; have h2 := hfSize_lt_set hw₂; omega)
    try (have h1 := hfSize_lt_set hw₁; have h2 := hfSize_lt_set hw₂; have h3 := hfSize_lt_set hw₃; omega)

def hfMem (x y : HF) : Prop :=
  match y with
  | .atom j => hfEquiv x (.atom j)
  | .set l => ∃ w ∈ l, hfEquiv x w

theorem hfMem_congr {x₁ x₂ y₁ y₂ : HF} (hx : hfEquiv x₁ x₂) (hy : hfEquiv y₁ y₂) :
    hfMem x₁ y₁ ↔ hfMem x₂ y₂ := by
  cases y₁ with
  | atom i =>
      cases y₂ with
      | atom j =>
          rw [hfEquiv] at hy; subst hy
          simp only [hfMem]
          exact ⟨fun h => hfEquiv_trans (hfEquiv_symm hx) h, fun h => hfEquiv_trans hx h⟩
      | set l =>
          rw [hfEquiv] at hy
          simp only [hfMem]
          constructor
          · intro h
            rcases hy.1 with ⟨w, hw, _⟩
            exact ⟨w, hw, hfEquiv_trans (hfEquiv_symm hx) (hfEquiv_trans h (hy.2 w hw))⟩
          · rintro ⟨w, hw, h⟩
            exact hfEquiv_trans hx (hfEquiv_trans h (hfEquiv_symm (hy.2 w hw)))
  | set l₁ =>
      cases y₂ with
      | atom j =>
          rw [hfEquiv] at hy
          simp only [hfMem]
          constructor
          · rintro ⟨w, hw, h⟩
            exact hfEquiv_trans (hfEquiv_symm hx) (hfEquiv_trans h (hy.2 w hw))
          · intro h
            rcases hy.1 with ⟨w, hw, _⟩
            exact ⟨w, hw, hfEquiv_trans hx (hfEquiv_trans h (hfEquiv_symm (hy.2 w hw)))⟩
      | set l₂ =>
          rw [hfEquiv] at hy
          simp only [hfMem]
          constructor
          · rintro ⟨w₁, hw₁, h⟩
            rcases hy.1 w₁ hw₁ with ⟨w₂, hw₂, h12⟩
            exact ⟨w₂, hw₂, hfEquiv_trans (hfEquiv_symm hx) (hfEquiv_trans h h12)⟩
          · rintro ⟨w₂, hw₂, h⟩
            rcases hy.2 w₂ hw₂ with ⟨w₁, hw₁, h12⟩
            exact ⟨w₁, hw₁, hfEquiv_trans hx (hfEquiv_trans h (hfEquiv_symm h12))⟩

theorem hfMem_ext {x y : HF} (h : ∀ z : HF, hfMem z x ↔ hfMem z y) : hfEquiv x y := by
  cases x with
  | atom i =>
      cases y with
      | atom j =>
          have h1 := (h (.atom i)).mp (hfEquiv_refl (.atom i))
          exact h1
      | set l =>
          rw [hfEquiv]
          have h1 := (h (.atom i)).mp (hfEquiv_refl (.atom i))
          rcases h1 with ⟨w, hw, _⟩
          refine ⟨⟨w, hw, trivial⟩, ?_⟩
          intro u hu
          have h2 := (h u).mpr ⟨u, hu, hfEquiv_refl u⟩
          exact hfEquiv_symm h2
  | set l₁ =>
      cases y with
      | atom j =>
          rw [hfEquiv]
          have h1 := (h (.atom j)).mpr (hfEquiv_refl (.atom j))
          rcases h1 with ⟨w, hw, _⟩
          refine ⟨⟨w, hw, trivial⟩, ?_⟩
          intro u hu
          exact (h u).mp ⟨u, hu, hfEquiv_refl u⟩
      | set l₂ =>
          rw [hfEquiv]
          constructor
          · intro w₁ hw₁
            rcases (h w₁).mp ⟨w₁, hw₁, hfEquiv_refl w₁⟩ with ⟨w₂, hw₂, h12⟩
            exact ⟨w₂, hw₂, h12⟩
          · intro w₂ hw₂
            have ⟨w₁, hw₁, h21⟩ := (h w₂).mpr ⟨w₂, hw₂, hfEquiv_refl w₂⟩
            exact ⟨w₁, hw₁, hfEquiv_symm h21⟩

/-- Only Quine atoms satisfy `x ∈ x` in `HF`. -/
theorem hfMem_self_iff : ∀ x : HF, hfMem x x → ∃ k : Nat, hfEquiv x (.atom k)
  | .atom k, _ => ⟨k, hfEquiv_refl _⟩
  | .set l, h => by
      rcases h with ⟨w, hw, heq⟩
      have hww : hfMem w w := (hfMem_congr heq heq).mp ⟨w, hw, heq⟩
      have ⟨k, hk⟩ := hfMem_self_iff w hww
      exact ⟨k, hfEquiv_trans heq hk⟩
termination_by x => hfSize x
decreasing_by
  exact hfSize_lt_set hw

def hfAtoms : HF → List Nat
  | .atom k => [k]
  | .set l => hfListAtoms l
where
  hfListAtoms : List HF → List Nat
    | [] => []
    | x :: xs => hfAtoms x ++ hfListAtoms xs

def actHF (π : Perm) : HF → HF
  | .atom k => .atom (π.toFun k)
  | .set l => .set (actHFList π l)
where
  actHFList (π : Perm) : List HF → List HF
    | [] => []
    | x :: xs => actHF π x :: actHFList π xs

theorem mem_actHFList_iff (π : Perm) (l : List HF) (y : HF) :
    y ∈ actHF.actHFList π l ↔ ∃ x ∈ l, actHF π x = y := by
  induction l with
  | nil => simp [actHF.actHFList]
  | cons a as ih =>
      simp only [actHF.actHFList, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, rfl⟩

mutual
theorem actHF_id : ∀ x : HF, actHF Perm.id x = x
  | .atom _ => rfl
  | .set l => congrArg HF.set (actHFList_id l)

theorem actHFList_id : ∀ l : List HF, actHF.actHFList Perm.id l = l
  | [] => rfl
  | a :: as => by simp [actHF.actHFList, actHF_id a, actHFList_id as]
end

mutual
theorem actHF_comp (π₁ π₂ : Perm) : ∀ x : HF, actHF (π₁.comp π₂) x = actHF π₁ (actHF π₂ x)
  | .atom _ => rfl
  | .set l => congrArg HF.set (actHFList_comp π₁ π₂ l)

theorem actHFList_comp (π₁ π₂ : Perm) :
    ∀ l : List HF, actHF.actHFList (π₁.comp π₂) l = actHF.actHFList π₁ (actHF.actHFList π₂ l)
  | [] => rfl
  | a :: as => by simp [actHF.actHFList, actHF_comp π₁ π₂ a, actHFList_comp π₁ π₂ as]
end

mutual
theorem actHF_inv_left (π : Perm) : ∀ x : HF, actHF π.inv (actHF π x) = x
  | .atom k => by simp [actHF, Perm.inv, π.left_inv]
  | .set l => congrArg HF.set (actHFList_inv_left π l)

theorem actHFList_inv_left (π : Perm) :
    ∀ l : List HF, actHF.actHFList π.inv (actHF.actHFList π l) = l
  | [] => rfl
  | a :: as => by simp [actHF.actHFList, actHF_inv_left π a, actHFList_inv_left π as]
end

mutual
theorem actHF_fixes {π : Perm} : ∀ {x : HF}, Fixes (hfAtoms x) π → actHF π x = x
  | .atom k, h => by simp [actHF, h k (List.mem_cons_self ..)]
  | .set l, h => congrArg HF.set (actHFList_fixes h)

theorem actHFList_fixes {π : Perm} :
    ∀ {l : List HF}, Fixes (hfAtoms.hfListAtoms l) π → actHF.actHFList π l = l
  | [], _ => rfl
  | a :: as, h => by
      simp only [hfAtoms.hfListAtoms] at h
      simp only [actHF.actHFList]
      rw [actHF_fixes (fixes_append_left h), actHFList_fixes (fixes_append_right h)]
end

theorem actHF_equiv (π : Perm) : ∀ {x y : HF}, hfEquiv x y → hfEquiv (actHF π x) (actHF π y)
  | .atom i, .atom j, h => by
      rw [hfEquiv] at h; subst h; exact hfEquiv_refl _
  | .atom i, .set l, h => by
      rw [hfEquiv] at h
      simp only [actHF]
      rw [hfEquiv]
      constructor
      · rcases h.1 with ⟨w, hw, _⟩
        exact ⟨actHF π w, (mem_actHFList_iff π l _).mpr ⟨w, hw, rfl⟩, trivial⟩
      · intro u hu
        rcases (mem_actHFList_iff π l u).mp hu with ⟨w, hw, rfl⟩
        exact actHF_equiv π (h.2 w hw)
  | .set l, .atom j, h => by
      rw [hfEquiv] at h
      simp only [actHF]
      rw [hfEquiv]
      constructor
      · rcases h.1 with ⟨w, hw, _⟩
        exact ⟨actHF π w, (mem_actHFList_iff π l _).mpr ⟨w, hw, rfl⟩, trivial⟩
      · intro u hu
        rcases (mem_actHFList_iff π l u).mp hu with ⟨w, hw, rfl⟩
        exact actHF_equiv π (h.2 w hw)
  | .set l₁, .set l₂, h => by
      rw [hfEquiv] at h
      simp only [actHF]
      rw [hfEquiv]
      constructor
      · intro u₁ hu₁
        rcases (mem_actHFList_iff π l₁ u₁).mp hu₁ with ⟨w₁, hw₁, rfl⟩
        rcases h.1 w₁ hw₁ with ⟨w₂, hw₂, h12⟩
        exact ⟨actHF π w₂, (mem_actHFList_iff π l₂ _).mpr ⟨w₂, hw₂, rfl⟩, actHF_equiv π h12⟩
      · intro u₂ hu₂
        rcases (mem_actHFList_iff π l₂ u₂).mp hu₂ with ⟨w₂, hw₂, rfl⟩
        rcases h.2 w₂ hw₂ with ⟨w₁, hw₁, h12⟩
        exact ⟨actHF π w₁, (mem_actHFList_iff π l₁ _).mpr ⟨w₁, hw₁, rfl⟩, actHF_equiv π h12⟩
termination_by x y => hfSize x + hfSize y
decreasing_by
  all_goals
    try (have := hfSize_lt_set hw; omega)
    try (have h1 := hfSize_lt_set hw₁; have h2 := hfSize_lt_set hw₂; omega)

theorem actHF_mem (π : Perm) (x y : HF) : hfMem (actHF π x) (actHF π y) ↔ hfMem x y := by
  cases y with
  | atom j =>
      simp only [actHF, hfMem]
      constructor
      · intro h
        have h' := actHF_equiv π.inv h
        rw [actHF_inv_left] at h'
        simpa [actHF, Perm.inv, π.left_inv] using h'
      · exact actHF_equiv π
  | set l =>
      simp only [actHF, hfMem]
      constructor
      · rintro ⟨u, hu, heq⟩
        rcases (mem_actHFList_iff π l u).mp hu with ⟨w, hw, rfl⟩
        have h' := actHF_equiv π.inv heq
        rw [actHF_inv_left, actHF_inv_left] at h'
        exact ⟨w, hw, h'⟩
      · rintro ⟨w, hw, heq⟩
        exact ⟨actHF π w, (mem_actHFList_iff π l _).mpr ⟨w, hw, rfl⟩, actHF_equiv π heq⟩

def hfSetoid : Setoid HF where
  r := hfEquiv
  iseqv := ⟨hfEquiv_refl, hfEquiv_symm, hfEquiv_trans⟩

def V0 : Type := Quotient hfSetoid

def mem0 : V0 → V0 → Prop :=
  Quotient.lift₂ hfMem (fun _ _ _ _ hx hy => propext (hfMem_congr hx hy))

theorem mem0_ext {x y : V0} (h : ∀ z : V0, mem0 z x ↔ mem0 z y) : x = y := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      apply hfMem_ext
      intro z
      exact h (Quotient.mk hfSetoid z)

def actV0 (π : Perm) : V0 → V0 :=
  Quotient.lift (fun x => Quotient.mk hfSetoid (actHF π x))
    (fun _ _ h => Quotient.sound (actHF_equiv π h))

theorem actV0_id (x : V0) : actV0 Perm.id x = x := by
  induction x using Quotient.ind with
  | _ x => exact congrArg (Quotient.mk hfSetoid) (actHF_id x)

theorem actV0_comp (π₁ π₂ : Perm) (x : V0) : actV0 (π₁.comp π₂) x = actV0 π₁ (actV0 π₂ x) := by
  induction x using Quotient.ind with
  | _ x => exact congrArg (Quotient.mk hfSetoid) (actHF_comp π₁ π₂ x)

theorem actV0_inv_left (π : Perm) (x : V0) : actV0 π.inv (actV0 π x) = x := by
  induction x using Quotient.ind with
  | _ x => exact congrArg (Quotient.mk hfSetoid) (actHF_inv_left π x)

theorem actV0_inv_right (π : Perm) (x : V0) : actV0 π (actV0 π.inv x) = x := by
  have := actV0_inv_left π.inv x
  exact this

theorem actV0_mem0 (π : Perm) (x y : V0) : mem0 (actV0 π x) (actV0 π y) ↔ mem0 x y := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y => exact actHF_mem π x y

theorem actV0_finSupp (x : V0) : ∃ E : List Nat, ∀ π : Perm, Fixes E π → actV0 π x = x := by
  induction x using Quotient.ind with
  | _ x =>
    refine ⟨hfAtoms x, fun π hπ => ?_⟩
    exact congrArg (Quotient.mk hfSetoid) (actHF_fixes hπ)

/-! #### Cumulative hierarchy `V : Nat → Type` above `V0` -/

def V : Nat → Type
  | 0 => V0
  | n + 1 => V n → Prop

def emb : ∀ n : Nat, V n → V (n + 1)
  | 0, x => fun z => mem0 z x
  | n + 1, s => fun z => ∃ w : V n, emb n w = z ∧ s w

theorem emb_inj : ∀ (n : Nat) {x y : V n}, emb n x = emb n y → x = y
  | 0, x, y, h => mem0_ext fun z => by
      have := congrFun h z
      exact eq_iff_iff.mp this
  | n + 1, s, t, h => by
      funext w
      apply propext
      have h' := congrFun h (emb n w)
      have hs : emb (n + 1) s (emb n w) ↔ s w :=
        ⟨fun ⟨w', hw', hsw'⟩ => (emb_inj n hw') ▸ hsw', fun hsw => ⟨w, rfl, hsw⟩⟩
      have ht : emb (n + 1) t (emb n w) ↔ t w :=
        ⟨fun ⟨w', hw', htw'⟩ => (emb_inj n hw') ▸ htw', fun htw => ⟨w, rfl, htw⟩⟩
      rw [← hs, ← ht, h']

def embAdd (n : Nat) : ∀ k : Nat, V n → V (n + k)
  | 0, x => x
  | k + 1, x => emb (n + k) (embAdd n k x)

theorem embAdd_inj (n : Nat) : ∀ (k : Nat) {x y : V n}, embAdd n k x = embAdd n k y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => embAdd_inj n k (emb_inj (n + k) h)

def actV : ∀ n : Nat, Perm → V n → V n
  | 0, π, x => actV0 π x
  | n + 1, π, s => fun z => s (actV n π.inv z)

theorem actV_id : ∀ (n : Nat) (x : V n), actV n Perm.id x = x
  | 0, x => actV0_id x
  | n + 1, s => by
      funext z
      change s (actV n Perm.id z) = s z
      rw [actV_id n z]

theorem actV_inv_left : ∀ (n : Nat) (π : Perm) (x : V n), actV n π.inv (actV n π x) = x
  | 0, π, x => actV0_inv_left π x
  | n + 1, π, s => by
      funext z
      change s (actV n π.inv (actV n π z)) = s z
      rw [actV_inv_left n π z]

theorem actV_inv_right (n : Nat) (π : Perm) (x : V n) : actV n π (actV n π.inv x) = x :=
  actV_inv_left n π.inv x

theorem actV_comp : ∀ (n : Nat) (π₁ π₂ : Perm) (x : V n),
    actV n (π₁.comp π₂) x = actV n π₁ (actV n π₂ x)
  | 0, π₁, π₂, x => actV0_comp π₁ π₂ x
  | n + 1, π₁, π₂, s => by
      funext z
      change s (actV n (π₂.inv.comp π₁.inv) z) = s (actV n π₂.inv (actV n π₁.inv z))
      rw [actV_comp n π₂.inv π₁.inv z]

theorem actV_emb : ∀ (n : Nat) (π : Perm) (x : V n),
    actV (n + 1) π (emb n x) = emb n (actV n π x)
  | 0, π, x => by
      funext z
      apply propext
      let z0 : V0 := z
      let x0 : V0 := x
      change mem0 (actV0 π.inv z0) x0 ↔ mem0 z0 (actV0 π x0)
      rw [← actV0_mem0 π (actV0 π.inv z0) x0, actV0_inv_right]
  | n + 1, π, s => by
      funext z
      apply propext
      change (∃ w : V n, emb n w = actV (n + 1) π.inv z ∧ s w) ↔
             (∃ w' : V n, emb n w' = z ∧ s (actV n π.inv w'))
      constructor
      · rintro ⟨w, hw, hsw⟩
        refine ⟨actV n π w, ?_, ?_⟩
        · rw [← actV_emb n π w, hw, actV_inv_right]
        · rw [actV_inv_left]; exact hsw
      · rintro ⟨w', hw', hsw'⟩
        refine ⟨actV n π.inv w', ?_, hsw'⟩
        rw [← actV_emb n π.inv w', hw']

theorem actV_embAdd (n : Nat) (π : Perm) : ∀ (k : Nat) (x : V n),
    actV (n + k) π (embAdd n k x) = embAdd n k (actV n π x)
  | 0, _ => rfl
  | k + 1, x =>
      (actV_emb (n + k) π (embAdd n k x)).trans
        (congrArg (emb (n + k)) (actV_embAdd n π k x))

/-! #### Hereditarily finitely supported elements `HFS_V` -/

def HFS_V : ∀ n : Nat, V n → Prop
  | 0, _ => True
  | n + 1, s =>
      (∃ E : List Nat, ∀ π : Perm, Fixes E π → actV (n + 1) π s = s) ∧
      (∀ z : V n, s z → HFS_V n z)

theorem hfsV_emb : ∀ (n : Nat) (x : V n), HFS_V (n + 1) (emb n x) ↔ HFS_V n x
  | 0, x => by
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      refine ⟨?_, fun _ _ => trivial⟩
      rcases actV0_finSupp x with ⟨E, hE⟩
      refine ⟨E, fun π hπ => ?_⟩
      exact (actV_emb 0 π x).trans (congrArg (emb 0) (hE π hπ))
  | n + 1, s => by
      simp only [HFS_V]
      constructor
      · rintro ⟨⟨E, hE⟩, hmem⟩
        refine ⟨⟨E, fun π hπ => ?_⟩, fun w hsw => ?_⟩
        · apply emb_inj (n + 1)
          rw [← actV_emb, hE π hπ]
        · exact (hfsV_emb n w).mp (hmem (emb n w) ⟨w, rfl, hsw⟩)
      · rintro ⟨⟨E, hE⟩, hmem⟩
        refine ⟨⟨E, fun π hπ => ?_⟩, fun z hz => ?_⟩
        · rw [actV_emb, hE π hπ]
        · rcases hz with ⟨w, rfl, hsw⟩
          exact (hfsV_emb n w).mpr (hmem w hsw)

theorem hfsV_embAdd (n : Nat) : ∀ (k : Nat) (x : V n),
    HFS_V (n + k) (embAdd n k x) ↔ HFS_V n x
  | 0, _ => Iff.rfl
  | k + 1, x => (hfsV_emb (n + k) (embAdd n k x)).trans (hfsV_embAdd n k x)

theorem hfsV_actV : ∀ (n : Nat) (π : Perm) (x : V n), HFS_V n x → HFS_V n (actV n π x)
  | 0, _, _, _ => trivial
  | n + 1, π, s, ⟨⟨E, hE⟩, hmem⟩ => by
      refine ⟨⟨E.map π.toFun, fun τ hτ => ?_⟩, fun z hz => ?_⟩
      · have hFix : Fixes E (π.inv.comp (τ.comp π)) := by
          intro k hk
          have h1 : τ.toFun (π.toFun k) = π.toFun k :=
            hτ (π.toFun k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
          simp only [Perm.comp, Perm.inv, h1, π.left_inv]
        have h2 := hE _ hFix
        rw [actV_comp, actV_comp] at h2
        have h3 := congrArg (actV (n + 1) π) h2
        rw [actV_inv_right] at h3
        exact h3
      · have h1 : HFS_V n (actV n π.inv z) := hmem (actV n π.inv z) hz
        have h2 := hfsV_actV n π (actV n π.inv z) h1
        rwa [actV_inv_right] at h2

/-! #### Direct limit `U` and the Zermelo model `M` -/

abbrev PreU : Type := Sigma V

def castV {n m : Nat} (h : n = m) (x : V n) : V m := h ▸ x

theorem castV_rfl {n : Nat} (x : V n) : castV rfl x = x := rfl

theorem castV_trans {a b c : Nat} (h1 : a = b) (h2 : b = c) (x : V a) :
    castV h2 (castV h1 x) = castV (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem castV_inj {n m : Nat} (h : n = m) {x y : V n} (heq : castV h x = castV h y) : x = y := by
  subst h; exact heq

theorem castV_emb {n m : Nat} (h : n = m) (x : V n) :
    emb m (castV h x) = castV (congrArg Nat.succ h) (emb n x) := by
  subst h; rfl

theorem castV_actV {n m : Nat} (h : n = m) (π : Perm) (x : V n) :
    actV m π (castV h x) = castV h (actV n π x) := by
  subst h; rfl

theorem castV_hfsV {n m : Nat} (h : n = m) (x : V n) :
    HFS_V m (castV h x) ↔ HFS_V n x := by
  subst h; exact Iff.rfl

theorem castV_embAdd {n m : Nat} (h : n = m) (k : Nat) (x : V n) :
    embAdd m k (castV h x) = castV (congrArg (· + k) h) (embAdd n k x) := by
  subst h; rfl

theorem embAdd_congr_k {n k₁ k₂ : Nat} (h : k₁ = k₂) (x : V n) :
    embAdd n k₂ x = castV (congrArg (n + ·) h) (embAdd n k₁ x) := by
  subst h; rfl

theorem embAdd_add (n k₁ k₂ : Nat) (x : V n) :
    embAdd (n + k₁) k₂ (embAdd n k₁ x) = castV (Nat.add_assoc n k₁ k₂).symm (embAdd n (k₁ + k₂) x) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
      simp only [embAdd]
      rw [ih, castV_emb]
      rfl

/-- Lift `x : V n` to `V m` given `n ≤ m`. -/
def liftLe {n m : Nat} (h : n ≤ m) (x : V n) : V m :=
  castV (Nat.add_sub_of_le h) (embAdd n (m - n) x)

theorem liftLe_refl {n : Nat} (x : V n) : liftLe (Nat.le_refl n) x = x := by
  unfold liftLe
  have h0 : n - n = 0 := Nat.sub_self n
  rw [embAdd_congr_k h0.symm x, castV_trans]
  rfl

theorem liftLe_inj {n m : Nat} (h : n ≤ m) {x y : V n} (heq : liftLe h x = liftLe h y) : x = y :=
  embAdd_inj n (m - n) (castV_inj _ heq)

theorem liftLe_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (x : V a) :
    liftLe h2 (liftLe h1 x) = liftLe (Nat.le_trans h1 h2) x := by
  unfold liftLe
  rw [castV_embAdd, castV_trans, embAdd_add, castV_trans]
  have hsub : (b - a) + (c - b) = c - a := by omega
  rw [embAdd_congr_k hsub x, castV_trans]

theorem liftLe_succ {n : Nat} (x : V n) : liftLe (Nat.le_succ n) x = emb n x := by
  unfold liftLe
  have h1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
  rw [embAdd_congr_k h1.symm x, castV_trans]
  rfl

theorem actV_liftLe {n m : Nat} (h : n ≤ m) (π : Perm) (x : V n) :
    actV m π (liftLe h x) = liftLe h (actV n π x) := by
  unfold liftLe
  rw [castV_actV, actV_embAdd]

theorem hfsV_liftLe {n m : Nat} (h : n ≤ m) (x : V n) :
    HFS_V m (liftLe h x) ↔ HFS_V n x := by
  unfold liftLe
  rw [castV_hfsV, hfsV_embAdd]

def preUEquiv (p q : PreU) : Prop :=
  ∃ m : Nat, ∃ (hp : p.1 ≤ m) (hq : q.1 ≤ m), liftLe hp p.2 = liftLe hq q.2

theorem preUEquiv_at {p q : PreU} (h : preUEquiv p q) {m : Nat} (hp : p.1 ≤ m) (hq : q.1 ≤ m) :
    liftLe hp p.2 = liftLe hq q.2 := by
  rcases h with ⟨k, hpk, hqk, heq⟩
  let r := max m k
  have hmr : m ≤ r := Nat.le_max_left m k
  have hkr : k ≤ r := Nat.le_max_right m k
  apply liftLe_inj hmr
  rw [liftLe_trans hp hmr, liftLe_trans hq hmr]
  rw [← liftLe_trans hpk hkr, ← liftLe_trans hqk hkr, heq]

theorem preUEquiv_refl (p : PreU) : preUEquiv p p :=
  ⟨p.1, Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem preUEquiv_symm {p q : PreU} (h : preUEquiv p q) : preUEquiv q p :=
  let ⟨m, hp, hq, heq⟩ := h; ⟨m, hq, hp, heq.symm⟩

theorem preUEquiv_trans {p q r : PreU} (h1 : preUEquiv p q) (h2 : preUEquiv q r) :
    preUEquiv p r := by
  let m := max p.1 (max q.1 r.1)
  have hp : p.1 ≤ m := Nat.le_max_left _ _
  have hq : q.1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : r.1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact ⟨m, hp, hr, (preUEquiv_at h1 hp hq).trans (preUEquiv_at h2 hq hr)⟩

def preUSetoid : Setoid PreU where
  r := preUEquiv
  iseqv := ⟨preUEquiv_refl, preUEquiv_symm, preUEquiv_trans⟩

def U : Type := Quotient preUSetoid

def mkU (n : Nat) (x : V n) : U := Quotient.mk preUSetoid ⟨n, x⟩

theorem mkU_liftLe {n m : Nat} (h : n ≤ m) (x : V n) : mkU m (liftLe h x) = mkU n x :=
  Quotient.sound ⟨m, Nat.le_refl m, h, liftLe_refl _⟩

theorem mkU_emb {n : Nat} (x : V n) : mkU (n + 1) (emb n x) = mkU n x := by
  rw [← liftLe_succ, mkU_liftLe]

theorem mkU_eq_iff {n : Nat} {x y : V n} : mkU n x = mkU n y ↔ x = y := by
  constructor
  · intro h
    have h' := Quotient.exact h
    have := preUEquiv_at h' (Nat.le_refl n) (Nat.le_refl n)
    simpa [liftLe_refl] using this
  · intro h; subst h; rfl

def preUMem (p q : PreU) : Prop :=
  let m := max p.1 q.1
  emb m (liftLe (Nat.le_max_right p.1 q.1) q.2) (liftLe (Nat.le_max_left p.1 q.1) p.2)

theorem emb_castV_app {n m : Nat} (h : n = m) (y x : V n) :
    emb m (castV h y) (castV h x) ↔ emb n y x := by
  subst h; exact Iff.rfl

theorem preUMem_at {p q : PreU} {m : Nat} (hp : p.1 ≤ m) (hq : q.1 ≤ m) :
    preUMem p q ↔ emb m (liftLe hq q.2) (liftLe hp p.2) := by
  unfold preUMem
  let k := max p.1 q.1
  have hkm : k ≤ m := Nat.max_le.mpr ⟨hp, hq⟩
  have hstep : ∀ (a : Nat) (d : Nat) (x y : V a),
      emb a y x ↔ emb (a + d) (embAdd a d y) (embAdd a d x) := by
    intro a d x y
    induction d with
    | zero => exact Iff.rfl
    | succ d ih =>
        rw [ih]
        exact ⟨fun h => ⟨embAdd a d x, rfl, h⟩, fun ⟨w, hw, h⟩ => (emb_inj _ hw) ▸ h⟩
  have hstepLe : ∀ (a b : Nat) (hab : a ≤ b) (x y : V a),
      emb a y x ↔ emb b (liftLe hab y) (liftLe hab x) := by
    intro a b hab x y
    unfold liftLe
    rw [emb_castV_app]
    exact hstep a (b - a) x y
  rw [hstepLe k m hkm, liftLe_trans, liftLe_trans]

theorem preUMem_congr {p₁ p₂ q₁ q₂ : PreU} (hp : preUEquiv p₁ p₂) (hq : preUEquiv q₁ q₂) :
    preUMem p₁ q₁ ↔ preUMem p₂ q₂ := by
  let m := max (max p₁.1 p₂.1) (max q₁.1 q₂.1)
  have hp₁ : p₁.1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hp₂ : p₂.1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hq₁ : q₁.1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hq₂ : q₂.1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [preUMem_at hp₁ hq₁, preUMem_at hp₂ hq₂, preUEquiv_at hp hp₁ hp₂, preUEquiv_at hq hq₁ hq₂]

def uMem : U → U → Prop :=
  Quotient.lift₂ preUMem (fun _ _ _ _ hp hq => propext (preUMem_congr hp hq))

theorem uMem_mkU_same {n : Nat} (x y : V n) : uMem (mkU n x) (mkU n y) ↔ emb n y x := by
  change preUMem ⟨n, x⟩ ⟨n, y⟩ ↔ emb n y x
  rw [preUMem_at (Nat.le_refl n) (Nat.le_refl n), liftLe_refl, liftLe_refl]

theorem uMem_mkU_succ {n : Nat} (x : V n) (s : V (n + 1)) :
    uMem (mkU n x) (mkU (n + 1) s) ↔ s x := by
  rw [← mkU_emb x, uMem_mkU_same]
  exact ⟨fun ⟨w, hw, hsw⟩ => (emb_inj n hw) ▸ hsw, fun hsx => ⟨x, rfl, hsx⟩⟩

theorem uMem_ext {x y : U} (h : ∀ z : U, uMem z x ↔ uMem z y) : x = y := by
  induction x using Quotient.ind with
  | _ p =>
    induction y using Quotient.ind with
    | _ q =>
      let m := max p.1 q.1
      have hp : p.1 ≤ m := Nat.le_max_left _ _
      have hq : q.1 ≤ m := Nat.le_max_right _ _
      have h1 : Quotient.mk preUSetoid p = mkU m (liftLe hp p.2) := (mkU_liftLe hp p.2).symm
      have h2 : Quotient.mk preUSetoid q = mkU m (liftLe hq q.2) := (mkU_liftLe hq q.2).symm
      rw [h1, h2] at h ⊢
      congr 1
      apply emb_inj m
      funext z
      apply propext
      simpa [uMem_mkU_same] using h (mkU m z)

def actU (π : Perm) : U → U :=
  Quotient.lift (fun p : PreU => mkU p.1 (actV p.1 π p.2)) (by
    intro p q h
    rcases h with ⟨m, hp, hq, heq⟩
    apply Quotient.sound
    exact ⟨m, hp, hq, by rw [← actV_liftLe, ← actV_liftLe, heq]⟩)

theorem actU_mkU (π : Perm) (n : Nat) (x : V n) : actU π (mkU n x) = mkU n (actV n π x) := rfl

theorem actU_inv_left (π : Perm) (x : U) : actU π.inv (actU π x) = x := by
  induction x using Quotient.ind with
  | _ p => exact congrArg (mkU p.1) (actV_inv_left p.1 π p.2)

theorem actU_inv_right (π : Perm) (x : U) : actU π (actU π.inv x) = x :=
  actU_inv_left π.inv x

theorem actU_uMem (π : Perm) (x y : U) : uMem (actU π x) (actU π y) ↔ uMem x y := by
  induction x using Quotient.ind with
  | _ p =>
    induction y using Quotient.ind with
    | _ q =>
      let m := max p.1 q.1
      have hp : p.1 ≤ m := Nat.le_max_left _ _
      have hq : q.1 ≤ m := Nat.le_max_right _ _
      have h1 : Quotient.mk preUSetoid p = mkU m (liftLe hp p.2) := (mkU_liftLe hp p.2).symm
      have h2 : Quotient.mk preUSetoid q = mkU m (liftLe hq q.2) := (mkU_liftLe hq q.2).symm
      rw [h1, h2, actU_mkU, actU_mkU, uMem_mkU_same, uMem_mkU_same, ← actV_emb]
      change emb m (liftLe hq q.2) (actV m π.inv (actV m π (liftLe hp p.2))) ↔ _
      rw [actV_inv_left]

def HFS : U → Prop :=
  Quotient.lift (fun p : PreU => HFS_V p.1 p.2) (by
    intro p q h
    rcases h with ⟨m, hp, hq, heq⟩
    apply propext
    rw [← hfsV_liftLe hp p.2, ← hfsV_liftLe hq q.2, heq])

theorem hfs_mkU {n : Nat} {x : V n} : HFS (mkU n x) ↔ HFS_V n x := Iff.rfl

theorem hfs_trans {x y : U} (hy : HFS y) (hxy : uMem x y) : HFS x := by
  induction x using Quotient.ind with
  | _ p =>
    induction y using Quotient.ind with
    | _ q =>
      let m := max p.1 q.1
      have hp : p.1 ≤ m := Nat.le_max_left _ _
      have hq : q.1 ≤ m := Nat.le_max_right _ _
      have h1 : Quotient.mk preUSetoid p = mkU m (liftLe hp p.2) := (mkU_liftLe hp p.2).symm
      have h2 : Quotient.mk preUSetoid q = mkU m (liftLe hq q.2) := (mkU_liftLe hq q.2).symm
      change uMem (Quotient.mk preUSetoid p) (Quotient.mk preUSetoid q) at hxy
      change HFS (Quotient.mk preUSetoid q) at hy
      change HFS (Quotient.mk preUSetoid p)
      rw [h1, h2] at hxy
      rw [h2] at hy
      rw [h1]
      rw [uMem_mkU_same] at hxy
      have hy' : HFS_V (m + 1) (emb m (liftLe hq q.2)) := (hfsV_emb m _).mpr hy
      exact hy'.2 _ hxy

theorem hfs_actU (π : Perm) {x : U} (hx : HFS x) : HFS (actU π x) := by
  induction x using Quotient.ind with
  | _ p => exact hfsV_actV p.1 π p.2 hx

theorem hfs_finSupp {x : U} (hx : HFS x) :
    ∃ E : List Nat, ∀ π : Perm, Fixes E π → actU π x = x := by
  induction x using Quotient.ind with
  | _ p =>
    have h1 : HFS_V (p.1 + 1) (emb p.1 p.2) := (hfsV_emb p.1 p.2).mpr hx
    rcases h1.1 with ⟨E, hE⟩
    refine ⟨E, fun π hπ => ?_⟩
    have h2 : actV p.1 π p.2 = p.2 := emb_inj p.1 (by rw [← actV_emb, hE π hπ])
    exact congrArg (mkU p.1) h2

/-- The Basic Fraenkel Zermelo model `FM`. -/
def FM : SetModel where
  Carrier := { x : U // HFS x }
  mem := fun x y => uMem x.1 y.1

def actFM (π : Perm) : SetAut FM where
  toFun := fun x => ⟨actU π x.1, hfs_actU π x.2⟩
  invFun := fun x => ⟨actU π.inv x.1, hfs_actU π.inv x.2⟩
  left_inv := fun x => Subtype.ext (actU_inv_left π x.1)
  right_inv := fun x => Subtype.ext (actU_inv_right π x.1)
  map_mem := fun x y => actU_uMem π x.1 y.1

/-! #### Verification of the 7 Zermelo Axioms for `FM` -/

theorem fm_ext : SatisfiesExtensionality FM := by
  intro x y h
  apply Subtype.ext
  apply uMem_ext
  intro z
  constructor
  · intro hzx
    exact (h ⟨z, hfs_trans x.2 hzx⟩).mp hzx
  · intro hzy
    exact (h ⟨z, hfs_trans y.2 hzy⟩).mpr hzy

theorem mkU_castV {n m : Nat} (h : n = m) (x : V n) :
    mkU m (castV h x) = mkU n x := by
  subst h; rfl

theorem emb_embAdd_succ (n : Nat) : ∀ (d : Nat) (s : V (n + 1)) (x : V (n + 1 + d)),
    emb (n + 1 + d) (embAdd (n + 1) d s) x ↔
    ∃ w : V n, castV (Nat.add_right_comm n d 1) (embAdd n (d + 1) w) = x ∧ s w
  | 0, s, x => Iff.rfl
  | d + 1, s, x => by
      simp only [embAdd]
      change (∃ y : V (n + 1 + d), emb (n + 1 + d) y = x ∧
          emb (n + 1 + d) (embAdd (n + 1) d s) y) ↔ _
      constructor
      · rintro ⟨y, rfl, hy⟩
        rcases (emb_embAdd_succ n d s y).mp hy with ⟨w, rfl, hsw⟩
        exact ⟨w, by rw [castV_emb]; rfl, hsw⟩
      · rintro ⟨w, rfl, hsw⟩
        exact ⟨castV (Nat.add_right_comm n d 1) (embAdd n (d + 1) w),
          by rw [castV_emb]; rfl,
          (emb_embAdd_succ n d s _).mpr ⟨w, rfl, hsw⟩⟩

theorem uMem_mkU_succ_iff {n : Nat} {z : U} {s : V (n + 1)} :
    uMem z (mkU (n + 1) s) ↔ ∃ w : V n, z = mkU n w ∧ s w := by
  constructor
  · intro hz
    induction z using Quotient.ind with
    | _ p =>
      let m := max p.1 (n + 1)
      have hp : p.1 ≤ m := Nat.le_max_left _ _
      have hn : n + 1 ≤ m := Nat.le_max_right _ _
      have h1 : Quotient.mk preUSetoid p = mkU m (liftLe hp p.2) := (mkU_liftLe hp p.2).symm
      have h2 : mkU (n + 1) s = mkU m (liftLe hn s) := (mkU_liftLe hn s).symm
      rw [h1, h2, uMem_mkU_same] at hz
      have hsub : n + 1 + (m - (n + 1)) = m := Nat.add_sub_of_le hn
      have hz' : emb (n + 1 + (m - (n + 1))) (embAdd (n + 1) (m - (n + 1)) s)
          (castV hsub.symm (liftLe hp p.2)) := by
        have := (emb_castV_app hsub (embAdd (n + 1) (m - (n + 1)) s)
          (castV hsub.symm (liftLe hp p.2))).mp
        rw [castV_trans, castV_rfl] at this
        exact this hz
      rcases (emb_embAdd_succ n (m - (n + 1)) s _).mp hz' with ⟨w, hw, hsw⟩
      refine ⟨w, ?_, hsw⟩
      have hw' : liftLe hp p.2 = castV hsub (castV (Nat.add_right_comm n (m - (n + 1)) 1)
          (embAdd n (m - (n + 1) + 1) w)) := by
        have := congrArg (castV hsub) hw.symm
        rwa [castV_trans, castV_rfl] at this
      rw [h1, hw', mkU_castV, mkU_castV]
      have hle : n ≤ n + (m - (n + 1) + 1) := Nat.le_add_right n _
      have hsub2 : n + (m - (n + 1) + 1) - n = m - (n + 1) + 1 := Nat.add_sub_cancel_left n _
      rw [← mkU_liftLe hle w]
      unfold liftLe
      rw [mkU_castV, embAdd_congr_k hsub2.symm w, mkU_castV]
      rfl
  · rintro ⟨w, rfl, hsw⟩
    exact (uMem_mkU_succ w s).mpr hsw

theorem fm_empty : SatisfiesEmpty FM := by
  let s0 : V 1 := fun _ => False
  have hs0 : HFS_V 1 s0 := ⟨⟨[], fun _ _ => rfl⟩, fun _ h => False.elim h⟩
  refine ⟨⟨mkU 1 s0, hs0⟩, ?_⟩
  intro z hz
  rcases uMem_mkU_succ_iff.mp hz with ⟨_, _, hfalse⟩
  exact hfalse

theorem fm_pairing : SatisfiesPairing FM := by
  intro x y
  rcases hfs_finSupp x.2 with ⟨Ex, hEx⟩
  rcases hfs_finSupp y.2 with ⟨Ey, hEy⟩
  rcases Quotient.exists_rep x.1 with ⟨px, hpx⟩
  rcases Quotient.exists_rep y.1 with ⟨py, hpy⟩
  let n := max px.1 py.1
  have hnx : px.1 ≤ n := Nat.le_max_left _ _
  have hny : py.1 ≤ n := Nat.le_max_right _ _
  let x₀ : V n := liftLe hnx px.2
  let y₀ : V n := liftLe hny py.2
  have hx_eq : x.1 = mkU n x₀ := by rw [← hpx, mkU_liftLe]; rfl
  have hy_eq : y.1 = mkU n y₀ := by rw [← hpy, mkU_liftLe]; rfl
  have hfs_x₀ : HFS_V n x₀ := (hfs_mkU.mp (hx_eq ▸ x.2))
  have hfs_y₀ : HFS_V n y₀ := (hfs_mkU.mp (hy_eq ▸ y.2))
  let s : V (n + 1) := fun z => z = x₀ ∨ z = y₀
  have hs : HFS_V (n + 1) s := by
    refine ⟨⟨Ex ++ Ey, fun π hπ => ?_⟩, ?_⟩
    · have hfx : actV n π.inv x₀ = x₀ := by
        apply mkU_eq_iff.mp
        rw [← actU_mkU, ← hx_eq]
        exact hEx π.inv (fixes_inv (fixes_append_left hπ))
      have hfy : actV n π.inv y₀ = y₀ := by
        apply mkU_eq_iff.mp
        rw [← actU_mkU, ← hy_eq]
        exact hEy π.inv (fixes_inv (fixes_append_right hπ))
      funext z
      apply propext
      change (actV n π.inv z = x₀ ∨ actV n π.inv z = y₀) ↔ (z = x₀ ∨ z = y₀)
      constructor
      · rintro (h | h)
        · left; have := congrArg (actV n π) h; rw [actV_inv_right] at this
          have hfx' : actV n π x₀ = x₀ := by
            have h1 := congrArg (actV n π) hfx; rw [actV_inv_right] at h1; exact h1.symm
          exact this.trans hfx'
        · right; have := congrArg (actV n π) h; rw [actV_inv_right] at this
          have hfy' : actV n π y₀ = y₀ := by
            have h1 := congrArg (actV n π) hfy; rw [actV_inv_right] at h1; exact h1.symm
          exact this.trans hfy'
      · rintro (rfl | rfl)
        · exact Or.inl hfx
        · exact Or.inr hfy
    · rintro z (rfl | rfl)
      · exact hfs_x₀
      · exact hfs_y₀
  refine ⟨⟨mkU (n + 1) s, hs⟩, ?_⟩
  intro z
  change uMem z.1 (mkU (n + 1) s) ↔ z = x ∨ z = y
  rw [uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, rfl | rfl⟩
    · left; exact Subtype.ext (hw.trans hx_eq.symm)
    · right; exact Subtype.ext (hw.trans hy_eq.symm)
  · rintro (rfl | rfl)
    · exact ⟨x₀, hx_eq, Or.inl rfl⟩
    · exact ⟨y₀, hy_eq, Or.inr rfl⟩

theorem fm_union : SatisfiesUnion FM := by
  intro a
  rcases hfs_finSupp a.2 with ⟨Ea, hEa⟩
  rcases Quotient.exists_rep a.1 with ⟨pa, hpa⟩
  let n := pa.1
  let a₀ : V n := pa.2
  have ha_eq : a.1 = mkU n a₀ := hpa.symm
  let s : V (n + 1) := fun z => ∃ y : V n, emb n a₀ y ∧ emb n y z
  have hs : HFS_V (n + 1) s := by
    refine ⟨⟨Ea, fun π hπ => ?_⟩, ?_⟩
    · have hfa : actV n π a₀ = a₀ := by
        apply mkU_eq_iff.mp
        rw [← actU_mkU, ← ha_eq]
        exact hEa π hπ
      have hfa_inv : actV n π.inv a₀ = a₀ := by
        apply mkU_eq_iff.mp
        rw [← actU_mkU, ← ha_eq]
        exact hEa π.inv (fixes_inv hπ)
      funext z
      apply propext
      change (∃ y : V n, emb n a₀ y ∧ emb n y (actV n π.inv z)) ↔
             (∃ y : V n, emb n a₀ y ∧ emb n y z)
      constructor
      · rintro ⟨y, hay, hyz⟩
        refine ⟨actV n π y, ?_, ?_⟩
        · have h1 : actV (n + 1) π (emb n a₀) (actV n π y) := by
            change emb n a₀ (actV n π.inv (actV n π y))
            rwa [actV_inv_left]
          rwa [actV_emb, hfa] at h1
        · have h2 : actV (n + 1) π (emb n y) z := hyz
          rwa [actV_emb] at h2
      · rintro ⟨y, hay, hyz⟩
        refine ⟨actV n π.inv y, ?_, ?_⟩
        · have h1 : actV (n + 1) π.inv (emb n a₀) (actV n π.inv y) := by
            change emb n a₀ (actV n π (actV n π.inv y))
            rwa [actV_inv_right]
          rwa [actV_emb, hfa_inv] at h1
        · have h2 : actV (n + 1) π.inv (emb n y) (actV n π.inv z) := by
            change emb n y (actV n π (actV n π.inv z))
            rwa [actV_inv_right]
          rwa [actV_emb] at h2
    · rintro z ⟨y, hay, hyz⟩
      have hy_mem : uMem (mkU n y) a.1 := by rw [ha_eq, uMem_mkU_same]; exact hay
      have hz_mem : uMem (mkU n z) (mkU n y) := (uMem_mkU_same z y).mpr hyz
      exact hfs_mkU.mp (hfs_trans (hfs_trans a.2 hy_mem) hz_mem)
  refine ⟨⟨mkU (n + 1) s, hs⟩, ?_⟩
  intro z
  change uMem z.1 (mkU (n + 1) s) ↔ ∃ y : FM.Carrier, uMem y.1 a.1 ∧ uMem z.1 y.1
  rw [uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, ⟨y, hay, hyw⟩⟩
    have hy_mem : uMem (mkU n y) a.1 := by rw [ha_eq, uMem_mkU_same]; exact hay
    refine ⟨⟨mkU n y, hfs_trans a.2 hy_mem⟩, hy_mem, ?_⟩
    rw [hw, uMem_mkU_same]
    exact hyw
  · rintro ⟨y, hya, hzy⟩
    rw [ha_eq, ← mkU_emb a₀, uMem_mkU_succ_iff] at hya
    rcases hya with ⟨y₀, hy_eq, hay₀⟩
    rw [hy_eq, ← mkU_emb y₀, uMem_mkU_succ_iff] at hzy
    rcases hzy with ⟨z₀, hz_eq, hyz₀⟩
    exact ⟨z₀, hz_eq, ⟨y₀, hay₀, hyz₀⟩⟩

theorem fm_powerset : SatisfiesPowerSet FM := by
  intro a
  rcases hfs_finSupp a.2 with ⟨Ea, hEa⟩
  rcases Quotient.exists_rep a.1 with ⟨pa, hpa⟩
  let n := pa.1
  let a₀ : V n := pa.2
  have ha_eq : a.1 = mkU n a₀ := hpa.symm
  let P : V (n + 2) := fun t => HFS_V (n + 1) t ∧ ∀ z : V n, t z → emb n a₀ z
  have hP : HFS_V (n + 2) P := by
    refine ⟨⟨Ea, fun π hπ => ?_⟩, fun t ht => ht.1⟩
    have hfa : actV n π a₀ = a₀ := by
      apply mkU_eq_iff.mp
      rw [← actU_mkU, ← ha_eq]
      exact hEa π hπ
    have hfa_inv : actV n π.inv a₀ = a₀ := by
      apply mkU_eq_iff.mp
      rw [← actU_mkU, ← ha_eq]
      exact hEa π.inv (fixes_inv hπ)
    funext t
    apply propext
    change (HFS_V (n + 1) (actV (n + 1) π.inv t) ∧
            ∀ z : V n, actV (n + 1) π.inv t z → emb n a₀ z) ↔
           (HFS_V (n + 1) t ∧ ∀ z : V n, t z → emb n a₀ z)
    constructor
    · rintro ⟨ht, hsub⟩
      refine ⟨by have := hfsV_actV (n + 1) π _ ht; rwa [actV_inv_right] at this, ?_⟩
      intro z htz
      have h1 : emb n a₀ (actV n π.inv z) := hsub (actV n π.inv z) (by
        change t (actV n π (actV n π.inv z))
        rwa [actV_inv_right])
      have h2 : actV (n + 1) π (emb n a₀) z := h1
      rwa [actV_emb, hfa] at h2
    · rintro ⟨ht, hsub⟩
      refine ⟨hfsV_actV (n + 1) π.inv t ht, ?_⟩
      intro z htz
      have h1 : emb n a₀ (actV n π z) := hsub (actV n π z) htz
      have h2 : actV (n + 1) π.inv (emb n a₀) z := h1
      rwa [actV_emb, hfa_inv] at h2
  refine ⟨⟨mkU (n + 2) P, hP⟩, ?_⟩
  intro y
  change uMem y.1 (mkU (n + 2) P) ↔ ∀ z : FM.Carrier, uMem z.1 y.1 → uMem z.1 a.1
  rw [uMem_mkU_succ_iff]
  constructor
  · rintro ⟨t, hy_eq, ⟨_, hsub⟩⟩ z hzy
    rw [hy_eq, uMem_mkU_succ_iff] at hzy
    rcases hzy with ⟨z₀, hz_eq, htz₀⟩
    rw [hz_eq, ha_eq, uMem_mkU_same]
    exact hsub z₀ htz₀
  · intro hsub
    let t : V (n + 1) := fun z => uMem (mkU n z) y.1
    have hy_eq : y.1 = mkU (n + 1) t := by
      apply uMem_ext
      intro z
      rw [uMem_mkU_succ_iff]
      constructor
      · intro hzy
        have hza : uMem z a.1 := hsub ⟨z, hfs_trans y.2 hzy⟩ hzy
        rw [ha_eq, ← mkU_emb a₀, uMem_mkU_succ_iff] at hza
        rcases hza with ⟨z₀, rfl, _⟩
        exact ⟨z₀, rfl, hzy⟩
      · rintro ⟨z₀, rfl, htz₀⟩
        exact htz₀
    refine ⟨t, hy_eq, hfs_mkU.mp (hy_eq ▸ y.2), ?_⟩
    intro z htz
    have hza : uMem (mkU n z) a.1 := hsub ⟨mkU n z, hfs_trans y.2 htz⟩ htz
    rw [ha_eq, uMem_mkU_same] at hza
    exact hza

def freeVars : Formula → List Nat
  | .eq i j => [i, j]
  | .mem i j => [i, j]
  | .neg φ => freeVars φ
  | .and φ ψ => freeVars φ ++ freeVars ψ
  | .ex k φ => (freeVars φ).filter (fun v => v != k)

theorem isFree_mem_freeVars : ∀ (φ : Formula) (v : Nat), IsFree v φ → v ∈ freeVars φ
  | .eq _ _, _, Or.inl rfl => List.mem_cons_self ..
  | .eq _ _, _, Or.inr rfl => List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | .mem _ _, _, Or.inl rfl => List.mem_cons_self ..
  | .mem _ _, _, Or.inr rfl => List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | .neg φ, v, h => isFree_mem_freeVars φ v h
  | .and φ _, v, Or.inl h => List.mem_append_left _ (isFree_mem_freeVars φ v h)
  | .and _ ψ, v, Or.inr h => List.mem_append_right _ (isFree_mem_freeVars ψ v h)
  | .ex _ φ, v, ⟨hvk, h⟩ =>
      List.mem_filter.mpr ⟨isFree_mem_freeVars φ v h, bne_iff_ne.mpr hvk⟩

theorem list_finSupp (l : List Nat) (env : Nat → FM.Carrier) :
    ∃ E : List Nat, ∀ π : Perm, Fixes E π → ∀ v ∈ l, (actFM π).toFun (env v) = env v := by
  induction l with
  | nil => exact ⟨[], fun _ _ _ h => nomatch h⟩
  | cons v vs ih =>
      rcases hfs_finSupp (env v).2 with ⟨Ev, hEv⟩
      rcases ih with ⟨Evs, hEvs⟩
      refine ⟨Ev ++ Evs, fun π hπ u hu => ?_⟩
      cases hu with
      | head => exact Subtype.ext (hEv π (fixes_append_left hπ))
      | tail _ hu' => exact hEvs π (fixes_append_right hπ) u hu'

theorem fm_separation : SatisfiesSeparation FM := by
  intro φ env a
  rcases hfs_finSupp a.2 with ⟨Ea, hEa⟩
  rcases list_finSupp (freeVars φ) env with ⟨Eφ, hEφ⟩
  rcases Quotient.exists_rep a.1 with ⟨pa, hpa⟩
  let n := pa.1
  let a₀ : V n := pa.2
  have ha_eq : a.1 = mkU n a₀ := hpa.symm
  let b : V (n + 1) := fun z =>
    emb n a₀ z ∧ ∃ hz : HFS_V n z, Satisfies FM (envUpdate env 0 ⟨mkU n z, hz⟩) φ
  have hb : HFS_V (n + 1) b := by
    refine ⟨⟨Ea ++ Eφ, fun π hπ => ?_⟩, ?_⟩
    · have hfa : actV n π a₀ = a₀ := by
        apply mkU_eq_iff.mp
        rw [← actU_mkU, ← ha_eq]
        exact hEa π (fixes_append_left hπ)
      have hfa_inv : actV n π.inv a₀ = a₀ := by
        apply mkU_eq_iff.mp
        rw [← actU_mkU, ← ha_eq]
        exact hEa π.inv (fixes_inv (fixes_append_left hπ))
      funext z
      apply propext
      have hmem_iff : emb n a₀ (actV n π.inv z) ↔ emb n a₀ z := by
        change actV (n + 1) π (emb n a₀) z ↔ emb n a₀ z
        rw [actV_emb, hfa]
      have hsat_iff : ∀ (hz1 : HFS_V n (actV n π.inv z)) (hz2 : HFS_V n z),
          Satisfies FM (envUpdate env 0 ⟨mkU n (actV n π.inv z), hz1⟩) φ ↔
          Satisfies FM (envUpdate env 0 ⟨mkU n z, hz2⟩) φ := by
        intro hz1 hz2
        rw [← satisfies_map_aut (actFM π)]
        apply satisfies_eq_of_free
        intro v hv
        unfold envUpdate
        by_cases hv0 : v = 0
        · subst hv0
          simp only
          apply Subtype.ext
          change actU π (mkU n (actV n π.inv z)) = mkU n z
          rw [actU_mkU, actV_inv_right]
        · simp only [hv0]
          exact hEφ π (fixes_append_right hπ) v (isFree_mem_freeVars φ v hv)
      change (emb n a₀ (actV n π.inv z) ∧
              ∃ hz : HFS_V n (actV n π.inv z),
                Satisfies FM (envUpdate env 0 ⟨mkU n (actV n π.inv z), hz⟩) φ) ↔
             (emb n a₀ z ∧
              ∃ hz : HFS_V n z, Satisfies FM (envUpdate env 0 ⟨mkU n z, hz⟩) φ)
      constructor
      · rintro ⟨hm, hz1, hsat⟩
        have hz2 : HFS_V n z := by
          have := hfsV_actV n π _ hz1; rwa [actV_inv_right] at this
        exact ⟨hmem_iff.mp hm, hz2, (hsat_iff hz1 hz2).mp hsat⟩
      · rintro ⟨hm, hz2, hsat⟩
        have hz1 : HFS_V n (actV n π.inv z) := hfsV_actV n π.inv z hz2
        exact ⟨hmem_iff.mpr hm, hz1, (hsat_iff hz1 hz2).mpr hsat⟩
    · rintro z ⟨_, hz, _⟩; exact hz
  refine ⟨⟨mkU (n + 1) b, hb⟩, ?_⟩
  intro z
  change uMem z.1 (mkU (n + 1) b) ↔ (uMem z.1 a.1 ∧ Satisfies FM (envUpdate env 0 z) φ)
  rw [uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, ⟨haw, _, hsat⟩⟩
    have hz_eq : z = ⟨mkU n w, hfs_mkU.mp (hw ▸ z.2)⟩ := Subtype.ext hw
    refine ⟨by rw [hw, ha_eq, uMem_mkU_same]; exact haw, ?_⟩
    rw [hz_eq]; exact hsat
  · rintro ⟨hza, hsat⟩
    rw [ha_eq, ← mkU_emb a₀, uMem_mkU_succ_iff] at hza
    rcases hza with ⟨w, hw, haw⟩
    have hzw : z = ⟨mkU n w, hfs_mkU.mp (hw ▸ z.2)⟩ := Subtype.ext hw
    exact ⟨w, hw, haw, hfs_mkU.mp (hw ▸ z.2), hzw ▸ hsat⟩

def vnList : Nat → List HF
  | 0 => []
  | k + 1 => .set (vnList k) :: vnList k

def vnHF (k : Nat) : HF := .set (vnList k)

theorem actHF_vnList (π : Perm) : ∀ k : Nat, actHF.actHFList π (vnList k) = vnList k
  | 0 => rfl
  | k + 1 => by
      simp only [vnList, actHF.actHFList, actHF, actHF_vnList π k]

theorem actHF_vnHF (π : Perm) (k : Nat) : actHF π (vnHF k) = vnHF k := by
  simp only [vnHF, actHF, actHF_vnList]

theorem fm_infinity : SatisfiesInfinity FM := by
  let w0 : V 1 := fun z => ∃ k : Nat, z = Quotient.mk hfSetoid (vnHF k)
  have hw0 : HFS_V 1 w0 := by
    refine ⟨⟨[], fun π _ => ?_⟩, fun _ _ => trivial⟩
    funext z
    apply propext
    change (∃ k : Nat, actV0 π.inv z = Quotient.mk hfSetoid (vnHF k)) ↔
           (∃ k : Nat, z = Quotient.mk hfSetoid (vnHF k))
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 := congrArg (actV0 π) hk
      exact (actV0_inv_right π z).symm.trans
        (h1.trans (congrArg (Quotient.mk hfSetoid) (actHF_vnHF π k)))
    · rintro ⟨k, rfl⟩
      exact ⟨k, (congrArg (Quotient.mk hfSetoid) (actHF_vnHF π.inv k))⟩
  let w : FM.Carrier := ⟨mkU 1 w0, hw0⟩
  refine ⟨w, ?_, ?_⟩
  · let vn0 : V 0 := Quotient.mk hfSetoid (vnHF 0)
    refine ⟨⟨mkU 0 vn0, trivial⟩, ?_, ?_⟩
    · exact uMem_mkU_succ_iff.mpr ⟨vn0, rfl, ⟨0, rfl⟩⟩
    · intro z hz
      change uMem z.1 (mkU 0 vn0) at hz
      rw [← mkU_emb vn0, uMem_mkU_succ_iff] at hz
      rcases hz with ⟨z₀, _, hz₀⟩
      induction z₀ using Quotient.ind with
      | _ h => rcases hz₀ with ⟨u, hu, _⟩; cases hu
  · intro x hx
    rcases uMem_mkU_succ_iff.mp hx with ⟨x₀, hx_eq, ⟨k, rfl⟩⟩
    let vnk1 : V 0 := Quotient.mk hfSetoid (vnHF (k + 1))
    refine ⟨⟨mkU 0 vnk1, trivial⟩,
      uMem_mkU_succ_iff.mpr ⟨vnk1, rfl, ⟨k + 1, rfl⟩⟩, ?_⟩
    intro z
    change uMem z.1 (mkU 0 vnk1) ↔ (uMem z.1 x.1 ∨ z = x)
    rw [← mkU_emb vnk1, uMem_mkU_succ_iff]
    constructor
    · rintro ⟨z₀, hz_eq, hz₀⟩
      have hmem : mem0 z₀ (Quotient.mk hfSetoid (vnHF k)) ∨ z₀ = Quotient.mk hfSetoid (vnHF k) := by
        induction z₀ using Quotient.ind with
        | _ h =>
          rcases hz₀ with ⟨u, hu, heq⟩
          cases hu with
          | head => exact Or.inr (Quotient.sound heq)
          | tail _ hu' => exact Or.inl ⟨u, hu', heq⟩
      cases hmem with
      | inl hm =>
          left
          let vnk : V 0 := Quotient.mk hfSetoid (vnHF k)
          rw [hz_eq, hx_eq]
          exact (uMem_mkU_same z₀ vnk).mpr hm
      | inr heq =>
          right
          exact Subtype.ext (hz_eq.trans (heq ▸ hx_eq.symm))
    · rintro (hzx | rfl)
      · let vnk : V 0 := Quotient.mk hfSetoid (vnHF k)
        change uMem z.1 x.1 at hzx
        rw [hx_eq] at hzx
        change uMem z.1 (mkU 0 vnk) at hzx
        rw [← mkU_emb vnk, uMem_mkU_succ_iff] at hzx
        rcases hzx with ⟨z₀, hz_eq, hz₀⟩
        refine ⟨z₀, hz_eq, ?_⟩
        induction z₀ using Quotient.ind with
        | _ h =>
          rcases hz₀ with ⟨u, hu, heq⟩
          exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩
      · refine ⟨Quotient.mk hfSetoid (vnHF k), hx_eq, ?_⟩
        exact ⟨vnHF k, List.mem_cons_self .., hfEquiv_refl _⟩

theorem fm_isZermelo : IsZermeloModel FM :=
  ⟨fm_ext, fm_empty, fm_pairing, fm_union, fm_powerset, fm_separation, fm_infinity⟩

/-! ### Part 4: Disproof of DPP in `FM` -/

def atomFM (k : Nat) : FM.Carrier :=
  ⟨mkU 0 (Quotient.mk hfSetoid (.atom k)), trivial⟩

theorem atomFM_inj {i j : Nat} (h : atomFM i = atomFM j) : i = j := by
  have h1 : mkU 0 (Quotient.mk hfSetoid (.atom i)) = mkU 0 (Quotient.mk hfSetoid (.atom j)) :=
    congrArg Subtype.val h
  have h2 : Quotient.mk hfSetoid (.atom i) = Quotient.mk hfSetoid (.atom j) :=
    mkU_eq_iff.mp h1
  have h3 : hfEquiv (.atom i) (.atom j) := Quotient.exact h2
  rw [hfEquiv] at h3
  exact h3

theorem actFM_atomFM (π : Perm) (k : Nat) : (actFM π).toFun (atomFM k) = atomFM (π.toFun k) := rfl

theorem fm_mem_self_iff (x : FM.Carrier) : FM.mem x x ↔ ∃ k : Nat, x = atomFM k := by
  constructor
  · intro hxx
    rcases Quotient.exists_rep x.1 with ⟨⟨n, x₀⟩, hx⟩
    have h1 : uMem (mkU n x₀) (mkU n x₀) := by
      change uMem x.1 x.1 at hxx
      rwa [← hx] at hxx
    have h2 : ∃ k : Nat, mkU n x₀ = mkU 0 (Quotient.mk hfSetoid (.atom k)) := by
      clear hx hxx x
      induction n with
      | zero =>
          rw [uMem_mkU_same] at h1
          induction x₀ using Quotient.ind with
          | _ h =>
            rcases hfMem_self_iff h h1 with ⟨k, hk⟩
            exact ⟨k, congrArg (mkU 0) (Quotient.sound hk)⟩
      | succ n ih =>
          rcases uMem_mkU_succ_iff.mp h1 with ⟨w, hw, _⟩
          have hw_self : uMem (mkU n w) (mkU n w) := by
            rw [← hw]
            exact h1
          rcases ih w hw_self with ⟨k, hk⟩
          exact ⟨k, hw.trans hk⟩
    rcases h2 with ⟨k, hk⟩
    exact ⟨k, Subtype.ext (hx.symm.trans hk)⟩
  · rintro ⟨k, rfl⟩
    let a : V 0 := Quotient.mk hfSetoid (.atom k)
    change uMem (mkU 0 a) (mkU 0 a)
    rw [uMem_mkU_same]
    exact hfEquiv_refl (.atom k)

/-! #### Kuratowski ordered pairs in `FM` -/

theorem orderedPair_unique {M : SetModel} (hExt : SatisfiesExtensionality M)
    {x y p₁ p₂ : M.Carrier} (h1 : IsOrderedPair M x y p₁) (h2 : IsOrderedPair M x y p₂) :
    p₁ = p₂ := by
  rcases h1 with ⟨s₁, u₁, hs₁, hu₁, hp₁⟩
  rcases h2 with ⟨s₂, u₂, hs₂, hu₂, hp₂⟩
  have hs : s₁ = s₂ := hExt _ _ fun z => (hs₁ z).trans (hs₂ z).symm
  have hu : u₁ = u₂ := hExt _ _ fun z => (hu₁ z).trans (hu₂ z).symm
  subst hs; subst hu
  exact hExt _ _ fun z => (hp₁ z).trans (hp₂ z).symm

theorem orderedPair_inj {M : SetModel} (hExt : SatisfiesExtensionality M)
    {x₁ y₁ x₂ y₂ p : M.Carrier}
    (h1 : IsOrderedPair M x₁ y₁ p) (h2 : IsOrderedPair M x₂ y₂ p) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases h1 with ⟨s₁, u₁, hs₁, hu₁, hp₁⟩
  rcases h2 with ⟨s₂, u₂, hs₂, hu₂, hp₂⟩
  have hs₁_in : s₁ = s₂ ∨ s₁ = u₂ := (hp₂ s₁).mp ((hp₁ s₁).mpr (Or.inl rfl))
  have hx : x₁ = x₂ := by
    cases hs₁_in with
    | inl h =>
        subst h
        exact (hs₂ x₁).mp ((hs₁ x₁).mpr rfl)
    | inr h =>
        subst h
        have h' : x₂ = x₁ := (hs₁ x₂).mp ((hu₂ x₂).mpr (Or.inl rfl))
        exact h'.symm
  subst hx
  have hs_eq : s₁ = s₂ := hExt _ _ fun z => (hs₁ z).trans (hs₂ z).symm
  subst hs_eq
  refine ⟨rfl, ?_⟩
  have hu₁_in : u₁ = s₁ ∨ u₁ = u₂ := (hp₂ u₁).mp ((hp₁ u₁).mpr (Or.inr rfl))
  cases hu₁_in with
  | inl h =>
      subst h
      have hy₁ : y₁ = x₁ := (hs₁ y₁).mp ((hu₁ y₁).mpr (Or.inr rfl))
      have hu₂_in : u₂ = u₁ ∨ u₂ = u₁ := (hp₁ u₂).mp ((hp₂ u₂).mpr (Or.inr rfl))
      have hu₂_eq : u₂ = u₁ := hu₂_in.elim id id
      subst hu₂_eq
      have hy₂ : y₂ = x₁ := (hs₁ y₂).mp ((hu₂ y₂).mpr (Or.inr rfl))
      exact hy₁.trans hy₂.symm
  | inr h =>
      subst h
      have hy₁ : y₁ = x₁ ∨ y₁ = y₂ := (hu₂ y₁).mp ((hu₁ y₁).mpr (Or.inr rfl))
      cases hy₁ with
      | inr h => exact h
      | inl hy₁x =>
          subst hy₁x
          have hy₂ : y₂ = y₁ ∨ y₂ = y₁ := (hu₁ y₂).mp ((hu₂ y₂).mpr (Or.inr rfl))
          exact (hy₂.elim id id).symm

theorem aut_preserves_orderedPair {M : SetModel} (σ : SetAut M)
    {x y p : M.Carrier} (h : IsOrderedPair M x y p) :
    IsOrderedPair M (σ.toFun x) (σ.toFun y) (σ.toFun p) := by
  rcases h with ⟨s, u, hs, hu, hp⟩
  refine ⟨σ.toFun s, σ.toFun u, ?_, ?_, ?_⟩
  · intro z
    have := (σ.map_mem (σ.invFun z) s).trans (hs (σ.invFun z))
    rw [σ.right_inv] at this
    exact this.trans ⟨fun h => by rw [← h, σ.right_inv], fun h => by rw [h, σ.left_inv]⟩
  · intro z
    have := (σ.map_mem (σ.invFun z) u).trans (hu (σ.invFun z))
    rw [σ.right_inv] at this
    exact this.trans ⟨fun h => h.imp (fun h => by rw [← h, σ.right_inv]) (fun h => by rw [← h, σ.right_inv]),
                      fun h => h.imp (fun h => by rw [h, σ.left_inv]) (fun h => by rw [h, σ.left_inv])⟩
  · intro z
    have := (σ.map_mem (σ.invFun z) p).trans (hp (σ.invFun z))
    rw [σ.right_inv] at this
    exact this.trans ⟨fun h => h.imp (fun h => by rw [← h, σ.right_inv]) (fun h => by rw [← h, σ.right_inv]),
                      fun h => h.imp (fun h => by rw [h, σ.left_inv]) (fun h => by rw [h, σ.left_inv])⟩

def upairHF (x y : HF) : HF := .set [x, y]
def opairHF (x y : HF) : HF := upairHF (.set [x]) (upairHF x y)

def opairAtomFM (i j : Nat) : FM.Carrier :=
  ⟨mkU 0 (Quotient.mk hfSetoid (opairHF (.atom i) (.atom j))), trivial⟩

def blockAtomFM (i j : Nat) : FM.Carrier :=
  ⟨mkU 0 (Quotient.mk hfSetoid (upairHF (opairHF (.atom i) (.atom j)) (opairHF (.atom j) (.atom i)))),
   trivial⟩

theorem isSingleton_hf (x : HF) :
    IsSingleton FM ⟨mkU 0 (Quotient.mk hfSetoid x), trivial⟩
                   ⟨mkU 0 (Quotient.mk hfSetoid (.set [x])), trivial⟩ := by
  intro z
  let sx : V 0 := Quotient.mk hfSetoid (.set [x])
  change uMem z.1 (mkU 0 sx) ↔ _
  rw [← mkU_emb sx, uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, hmem⟩
    induction w using Quotient.ind with
    | _ w =>
      rcases hmem with ⟨u, hu, heq⟩
      cases hu with
      | head => exact Subtype.ext (hw.trans (congrArg (mkU 0) (Quotient.sound heq)))
      | tail _ h => cases h
  · rintro rfl
    exact ⟨Quotient.mk hfSetoid x, rfl, ⟨x, List.mem_cons_self .., hfEquiv_refl x⟩⟩

theorem isUnorderedPair_hf (x y : HF) :
    IsUnorderedPair FM ⟨mkU 0 (Quotient.mk hfSetoid x), trivial⟩
                       ⟨mkU 0 (Quotient.mk hfSetoid y), trivial⟩
                       ⟨mkU 0 (Quotient.mk hfSetoid (upairHF x y)), trivial⟩ := by
  intro z
  let pxy : V 0 := Quotient.mk hfSetoid (upairHF x y)
  change uMem z.1 (mkU 0 pxy) ↔ _
  rw [← mkU_emb pxy, uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, hmem⟩
    induction w using Quotient.ind with
    | _ w =>
      rcases hmem with ⟨u, hu, heq⟩
      cases hu with
      | head => exact Or.inl (Subtype.ext (hw.trans (congrArg (mkU 0) (Quotient.sound heq))))
      | tail _ hu' =>
          cases hu' with
          | head => exact Or.inr (Subtype.ext (hw.trans (congrArg (mkU 0) (Quotient.sound heq))))
          | tail _ h => cases h
  · rintro (rfl | rfl)
    · exact ⟨Quotient.mk hfSetoid x, rfl, ⟨x, List.mem_cons_self .., hfEquiv_refl x⟩⟩
    · exact ⟨Quotient.mk hfSetoid y, rfl,
        ⟨y, List.mem_cons_of_mem _ (List.mem_cons_self ..), hfEquiv_refl y⟩⟩

theorem isOrderedPair_opairAtomFM (i j : Nat) :
    IsOrderedPair FM (atomFM i) (atomFM j) (opairAtomFM i j) :=
  ⟨⟨mkU 0 (Quotient.mk hfSetoid (.set [.atom i])), trivial⟩,
   ⟨mkU 0 (Quotient.mk hfSetoid (upairHF (.atom i) (.atom j))), trivial⟩,
   isSingleton_hf (.atom i),
   isUnorderedPair_hf (.atom i) (.atom j),
   isUnorderedPair_hf (.set [.atom i]) (upairHF (.atom i) (.atom j))⟩

theorem isUnorderedPair_blockAtomFM (i j : Nat) :
    IsUnorderedPair FM (opairAtomFM i j) (opairAtomFM j i) (blockAtomFM i j) :=
  isUnorderedPair_hf (opairHF (.atom i) (.atom j)) (opairHF (.atom j) (.atom i))

theorem actFM_opairAtomFM (π : Perm) (i j : Nat) :
    (actFM π).toFun (opairAtomFM i j) = opairAtomFM (π.toFun i) (π.toFun j) := rfl

theorem actFM_blockAtomFM (π : Perm) (i j : Nat) :
    (actFM π).toFun (blockAtomFM i j) = blockAtomFM (π.toFun i) (π.toFun j) := rfl

theorem blockAtomFM_symm (i j : Nat) : blockAtomFM i j = blockAtomFM j i := by
  apply fm_ext
  intro z
  rw [isUnorderedPair_blockAtomFM i j z, isUnorderedPair_blockAtomFM j i z]
  exact or_comm

/-! #### Explicit parameter-free formulas for `A` and `B` -/

def orF (φ ψ : Formula) : Formula := .neg (.and (.neg φ) (.neg ψ))
def iffF (φ ψ : Formula) : Formula := orF (.and φ ψ) (.and (.neg φ) (.neg ψ))
def forallF (k : Nat) (φ : Formula) : Formula := .neg (.ex k (.neg φ))

def isSingletonF (x s z : Nat) : Formula :=
  forallF z (iffF (.mem z s) (.eq z x))

def isUnorderedPairF (x y p z : Nat) : Formula :=
  forallF z (iffF (.mem z p) (orF (.eq z x) (.eq z y)))

def isOrderedPairF (x y p s u z : Nat) : Formula :=
  .ex s (.ex u (.and (isSingletonF x s z)
    (.and (isUnorderedPairF x y u z) (isUnorderedPairF s u p z))))

/-- Parameter-free formula defining `A = { (a, b) | a, b Quine atoms, a ≠ b }`. -/
def phiA : Formula :=
  .ex 1 (.ex 2 (.and (.mem 1 1) (.and (.mem 2 2)
    (.and (.neg (.eq 1 2)) (isOrderedPairF 1 2 0 3 4 5)))))

/-- Parameter-free formula defining `B = { {(a, b), (b, a)} | a, b Quine atoms, a ≠ b }`. -/
def phiB : Formula :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.and (.mem 1 1) (.and (.mem 2 2)
    (.and (.neg (.eq 1 2))
      (.and (isOrderedPairF 1 2 3 5 6 7)
        (.and (isOrderedPairF 2 1 4 5 6 7) (isUnorderedPairF 3 4 0 7)))))))))

theorem isFree_orF {v : Nat} {φ ψ : Formula} :
    IsFree v (orF φ ψ) ↔ IsFree v φ ∨ IsFree v ψ := by
  simp [orF, IsFree]

theorem isFree_iffF {v : Nat} {φ ψ : Formula} :
    IsFree v (iffF φ ψ) ↔ IsFree v φ ∨ IsFree v ψ := by
  simp only [iffF, isFree_orF, IsFree]
  exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

theorem isFree_forallF {v k : Nat} {φ : Formula} :
    IsFree v (forallF k φ) ↔ v ≠ k ∧ IsFree v φ := by
  simp [forallF, IsFree]

theorem phiA_onlyVarZeroFree : OnlyVarZeroFree phiA := by
  intro v hv
  simp only [phiA, isOrderedPairF, isSingletonF, isUnorderedPairF,
    isFree_forallF, isFree_iffF, isFree_orF, IsFree] at hv
  omega

theorem phiB_onlyVarZeroFree : OnlyVarZeroFree phiB := by
  intro v hv
  simp only [phiB, isOrderedPairF, isSingletonF, isUnorderedPairF,
    isFree_forallF, isFree_iffF, isFree_orF, IsFree] at hv
  omega

theorem satisfies_orF (M : SetModel) (env : Nat → M.Carrier) (φ ψ : Formula) :
    Satisfies M env (orF φ ψ) ↔ Satisfies M env φ ∨ Satisfies M env ψ := by
  simp only [orF, Satisfies]
  constructor
  · intro h
    exact Classical.byContradiction fun hne =>
      h ⟨fun hφ => hne (Or.inl hφ), fun hψ => hne (Or.inr hψ)⟩
  · rintro (hφ | hψ) ⟨hnφ, hnψ⟩
    · exact hnφ hφ
    · exact hnψ hψ

theorem satisfies_iffF (M : SetModel) (env : Nat → M.Carrier) (φ ψ : Formula) :
    Satisfies M env (iffF φ ψ) ↔ (Satisfies M env φ ↔ Satisfies M env ψ) := by
  simp only [iffF, satisfies_orF, Satisfies]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
  · intro h
    by_cases hφ : Satisfies M env φ
    · exact Or.inl ⟨hφ, h.mp hφ⟩
    · exact Or.inr ⟨hφ, fun hψ => hφ (h.mpr hψ)⟩

theorem satisfies_forallF (M : SetModel) (env : Nat → M.Carrier) (k : Nat) (φ : Formula) :
    Satisfies M env (forallF k φ) ↔ ∀ x : M.Carrier, Satisfies M (envUpdate env k x) φ := by
  simp only [forallF, Satisfies]
  constructor
  · intro h x
    exact Classical.byContradiction fun hx => h ⟨x, hx⟩
  · rintro h ⟨x, hx⟩
    exact hx (h x)

theorem satisfies_isSingletonF (M : SetModel) (env : Nat → M.Carrier)
    {x s z : Nat} (hzx : z ≠ x) (hzs : z ≠ s) :
    Satisfies M env (isSingletonF x s z) ↔ IsSingleton M (env x) (env s) := by
  simp only [isSingletonF, satisfies_forallF, satisfies_iffF, Satisfies, IsSingleton,
    envUpdate, ite_true, hzx.symm, hzs.symm, ite_false]

theorem satisfies_isUnorderedPairF (M : SetModel) (env : Nat → M.Carrier)
    {x y p z : Nat} (hzx : z ≠ x) (hzy : z ≠ y) (hzp : z ≠ p) :
    Satisfies M env (isUnorderedPairF x y p z) ↔ IsUnorderedPair M (env x) (env y) (env p) := by
  simp only [isUnorderedPairF, satisfies_forallF, satisfies_iffF, satisfies_orF, Satisfies,
    IsUnorderedPair, envUpdate, ite_true, hzx.symm, hzy.symm, hzp.symm, ite_false]

theorem satisfies_phiA (x : FM.Carrier) :
    Satisfies FM (fun _ => x) phiA ↔ ∃ i j : Nat, i ≠ j ∧ x = opairAtomFM i j := by
  simp only [phiA, isOrderedPairF, Satisfies]
  constructor
  · rintro ⟨a, b, ha, hb, hab, s, u, hs, hu, hp⟩
    rw [satisfies_isSingletonF FM _ (by decide) (by decide)] at hs
    rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)] at hu
    rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)] at hp
    simp only [envUpdate] at ha hb hab hs hu hp
    rcases (fm_mem_self_iff a).mp ha with ⟨i, rfl⟩
    rcases (fm_mem_self_iff b).mp hb with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hab (h ▸ rfl)
    refine ⟨i, j, hij, ?_⟩
    exact orderedPair_unique fm_ext ⟨s, u, hs, hu, hp⟩ (isOrderedPair_opairAtomFM i j)
  · rintro ⟨i, j, hij, rfl⟩
    rcases isOrderedPair_opairAtomFM i j with ⟨s, u, hs, hu, hp⟩
    refine ⟨atomFM i, atomFM j, ?_, ?_, ?_, s, u, ?_, ?_, ?_⟩
    · exact (fm_mem_self_iff (atomFM i)).mpr ⟨i, rfl⟩
    · exact (fm_mem_self_iff (atomFM j)).mpr ⟨j, rfl⟩
    · intro h; exact hij (atomFM_inj h)
    · rw [satisfies_isSingletonF FM _ (by decide) (by decide)]; exact hs
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]; exact hu
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]; exact hp

theorem satisfies_phiB (x : FM.Carrier) :
    Satisfies FM (fun _ => x) phiB ↔ ∃ i j : Nat, i ≠ j ∧ x = blockAtomFM i j := by
  simp only [phiB, isOrderedPairF, Satisfies]
  constructor
  · rintro ⟨a, b, p₁, p₂, ha, hb, hab, ⟨s₁, u₁, hs₁, hu₁, hp₁⟩, ⟨s₂, u₂, hs₂, hu₂, hp₂⟩, hq⟩
    rw [satisfies_isSingletonF FM _ (by decide) (by decide)] at hs₁ hs₂
    rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)] at hu₁ hu₂ hp₁ hp₂ hq
    simp only [envUpdate] at ha hb hab hs₁ hu₁ hp₁ hs₂ hu₂ hp₂ hq
    rcases (fm_mem_self_iff a).mp ha with ⟨i, rfl⟩
    rcases (fm_mem_self_iff b).mp hb with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hab (h ▸ rfl)
    have hp₁_eq : p₁ = opairAtomFM i j :=
      orderedPair_unique fm_ext ⟨s₁, u₁, hs₁, hu₁, hp₁⟩ (isOrderedPair_opairAtomFM i j)
    have hp₂_eq : p₂ = opairAtomFM j i :=
      orderedPair_unique fm_ext ⟨s₂, u₂, hs₂, hu₂, hp₂⟩ (isOrderedPair_opairAtomFM j i)
    subst hp₁_eq; subst hp₂_eq
    refine ⟨i, j, hij, ?_⟩
    exact fm_ext _ _ fun z => (hq z).trans (isUnorderedPair_blockAtomFM i j z).symm
  · rintro ⟨i, j, hij, rfl⟩
    rcases isOrderedPair_opairAtomFM i j with ⟨s₁, u₁, hs₁, hu₁, hp₁⟩
    rcases isOrderedPair_opairAtomFM j i with ⟨s₂, u₂, hs₂, hu₂, hp₂⟩
    refine ⟨atomFM i, atomFM j, opairAtomFM i j, opairAtomFM j i,
      (fm_mem_self_iff _).mpr ⟨i, rfl⟩, (fm_mem_self_iff _).mpr ⟨j, rfl⟩,
      fun h => hij (atomFM_inj h),
      ⟨s₁, u₁, ?_, ?_, ?_⟩, ⟨s₂, u₂, ?_, ?_, ?_⟩, ?_⟩
    · rw [satisfies_isSingletonF FM _ (by decide) (by decide)]; exact hs₁
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]; exact hu₁
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]; exact hp₁
    · rw [satisfies_isSingletonF FM _ (by decide) (by decide)]; exact hs₂
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]; exact hu₂
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]; exact hp₂
    · rw [satisfies_isUnorderedPairF FM _ (by decide) (by decide) (by decide)]
      exact isUnorderedPair_blockAtomFM i j

def setA_V1 : V 1 := fun z =>
  ∃ i j : Nat, i ≠ j ∧ z = Quotient.mk hfSetoid (opairHF (.atom i) (.atom j))

def setB_V1 : V 1 := fun z =>
  ∃ i j : Nat, i ≠ j ∧
    z = Quotient.mk hfSetoid (upairHF (opairHF (.atom i) (.atom j)) (opairHF (.atom j) (.atom i)))

theorem hfs_setA : HFS_V 1 setA_V1 := by
  refine ⟨⟨[], fun π _ => ?_⟩, fun _ _ => trivial⟩
  funext z
  apply propext
  change (∃ i j : Nat, i ≠ j ∧ actV0 π.inv z = Quotient.mk hfSetoid (opairHF (.atom i) (.atom j))) ↔
         (∃ i j : Nat, i ≠ j ∧ z = Quotient.mk hfSetoid (opairHF (.atom i) (.atom j)))
  constructor
  · rintro ⟨i, j, hij, hz⟩
    refine ⟨π.toFun i, π.toFun j, fun h => hij (by have := congrArg π.invFun h; simpa [π.left_inv] using this), ?_⟩
    have h1 := congrArg (actV0 π) hz
    exact (actV0_inv_right π z).symm.trans h1
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨π.invFun i, π.invFun j,
      fun h => hij (by have := congrArg π.toFun h; simpa [π.right_inv] using this), rfl⟩

theorem hfs_setB : HFS_V 1 setB_V1 := by
  refine ⟨⟨[], fun π _ => ?_⟩, fun _ _ => trivial⟩
  funext z
  apply propext
  change (∃ i j : Nat, i ≠ j ∧ actV0 π.inv z =
            Quotient.mk hfSetoid (upairHF (opairHF (.atom i) (.atom j)) (opairHF (.atom j) (.atom i)))) ↔
         (∃ i j : Nat, i ≠ j ∧ z =
            Quotient.mk hfSetoid (upairHF (opairHF (.atom i) (.atom j)) (opairHF (.atom j) (.atom i))))
  constructor
  · rintro ⟨i, j, hij, hz⟩
    refine ⟨π.toFun i, π.toFun j, fun h => hij (by have := congrArg π.invFun h; simpa [π.left_inv] using this), ?_⟩
    have h1 := congrArg (actV0 π) hz
    exact (actV0_inv_right π z).symm.trans h1
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨π.invFun i, π.invFun j,
      fun h => hij (by have := congrArg π.toFun h; simpa [π.right_inv] using this), rfl⟩

def setA : FM.Carrier := ⟨mkU 1 setA_V1, hfs_setA⟩
def setB : FM.Carrier := ⟨mkU 1 setB_V1, hfs_setB⟩

theorem mem_setA_iff (x : FM.Carrier) :
    FM.mem x setA ↔ ∃ i j : Nat, i ≠ j ∧ x = opairAtomFM i j := by
  change uMem x.1 (mkU 1 setA_V1) ↔ _
  rw [uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, ⟨i, j, hij, rfl⟩⟩
    exact ⟨i, j, hij, Subtype.ext hw⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨Quotient.mk hfSetoid (opairHF (.atom i) (.atom j)), rfl, ⟨i, j, hij, rfl⟩⟩

theorem mem_setB_iff (x : FM.Carrier) :
    FM.mem x setB ↔ ∃ i j : Nat, i ≠ j ∧ x = blockAtomFM i j := by
  change uMem x.1 (mkU 1 setB_V1) ↔ _
  rw [uMem_mkU_succ_iff]
  constructor
  · rintro ⟨w, hw, ⟨i, j, hij, rfl⟩⟩
    exact ⟨i, j, hij, Subtype.ext hw⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨Quotient.mk hfSetoid (upairHF (opairHF (.atom i) (.atom j)) (opairHF (.atom j) (.atom i))),
      rfl, ⟨i, j, hij, rfl⟩⟩

theorem definesSet_setA : DefinesSet FM phiA setA :=
  ⟨phiA_onlyVarZeroFree, fun x => (mem_setA_iff x).trans (satisfies_phiA x).symm⟩

theorem definesSet_setB : DefinesSet FM phiB setB :=
  ⟨phiB_onlyVarZeroFree, fun x => (mem_setB_iff x).trans (satisfies_phiB x).symm⟩

theorem opairAtomFM_inj {i₁ j₁ i₂ j₂ : Nat} (h : opairAtomFM i₁ j₁ = opairAtomFM i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have ⟨h1, h2⟩ := orderedPair_inj fm_ext (isOrderedPair_opairAtomFM i₁ j₁)
    (h ▸ isOrderedPair_opairAtomFM i₂ j₂)
  exact ⟨atomFM_inj h1, atomFM_inj h2⟩

theorem isPartition_setB_setA : IsPartition FM setB setA := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases (mem_setB_iff b).mp hb with ⟨i, j, hij, rfl⟩
    refine ⟨⟨opairAtomFM i j, (isUnorderedPair_blockAtomFM i j _).mpr (Or.inl rfl)⟩, ?_⟩
    intro x hx
    rcases (isUnorderedPair_blockAtomFM i j x).mp hx with (rfl | rfl)
    · exact (mem_setA_iff _).mpr ⟨i, j, hij, rfl⟩
    · exact (mem_setA_iff _).mpr ⟨j, i, hij.symm, rfl⟩
  · intro b₁ b₂ x hb₁ hb₂ hx₁ hx₂
    rcases (mem_setB_iff b₁).mp hb₁ with ⟨i₁, j₁, _, rfl⟩
    rcases (mem_setB_iff b₂).mp hb₂ with ⟨i₂, j₂, _, rfl⟩
    rcases (isUnorderedPair_blockAtomFM i₁ j₁ x).mp hx₁ with (rfl | rfl) <;>
    rcases (isUnorderedPair_blockAtomFM i₂ j₂ _).mp hx₂ with (h | h)
    · rcases opairAtomFM_inj h with ⟨rfl, rfl⟩; rfl
    · rcases opairAtomFM_inj h with ⟨rfl, rfl⟩; exact blockAtomFM_symm _ _
    · rcases opairAtomFM_inj h with ⟨rfl, rfl⟩; exact blockAtomFM_symm _ _
    · rcases opairAtomFM_inj h with ⟨rfl, rfl⟩; rfl
  · intro x hx
    rcases (mem_setA_iff x).mp hx with ⟨i, j, hij, rfl⟩
    exact ⟨blockAtomFM i j, (mem_setB_iff _).mpr ⟨i, j, hij, rfl⟩,
      (isUnorderedPair_blockAtomFM i j _).mpr (Or.inl rfl)⟩

theorem list_max_bound (l : List Nat) : ∃ M : Nat, ∀ k ∈ l, k < M := by
  induction l with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons x xs ih =>
      rcases ih with ⟨M, hM⟩
      refine ⟨max (x + 1) M, fun k hk => ?_⟩
      cases hk with
      | head => omega
      | tail _ hk' => have := hM k hk'; omega

theorem fm_not_dpp : ¬ SatisfiesDPP FM := by
  intro hDPP
  rcases hDPP phiA phiB setA setB definesSet_setA definesSet_setB isPartition_setB_setA with
    ⟨f, hFunc, hInj⟩
  rcases hfs_finSupp f.2 with ⟨E, hE⟩
  rcases list_max_bound E with ⟨M, hM⟩
  let a := M
  let b := M + 1
  have haE : a ∉ E := fun h => by have := hM a h; omega
  have hbE : b ∉ E := fun h => by have := hM b h; omega
  have hab : a ≠ b := by omega
  let q := blockAtomFM a b
  have hqB : FM.mem q setB := (mem_setB_iff q).mpr ⟨a, b, hab, rfl⟩
  rcases (hFunc.2 q hqB).1 with ⟨y, pf, hyA, hpf, hop⟩
  rcases (mem_setA_iff y).mp hyA with ⟨x₁, x₂, hx12, rfl⟩
  -- Step 1: swap a b fixes f and q, so it fixes y = opairAtomFM x₁ x₂
  let π₁ := Perm.swap a b
  have hπ₁_f : (actFM π₁).toFun f = f := Subtype.ext (hE π₁ (fixes_swap haE hbE))
  have hπ₁_q : (actFM π₁).toFun q = q := by
    change (actFM π₁).toFun (blockAtomFM a b) = blockAtomFM a b
    rw [actFM_blockAtomFM]
    have ha' : π₁.toFun a = b := by simp [π₁, Perm.swap]
    have hb' : π₁.toFun b = a := by simp [π₁, Perm.swap, hab.symm]
    rw [ha', hb']
    exact blockAtomFM_symm b a
  have hpf₁ : FM.mem ((actFM π₁).toFun pf) f := by
    rw [← hπ₁_f]; exact ((actFM π₁).map_mem pf f).mpr hpf
  have hop₁ : IsOrderedPair FM q ((actFM π₁).toFun (opairAtomFM x₁ x₂)) ((actFM π₁).toFun pf) := by
    rw [← hπ₁_q]; exact aut_preserves_orderedPair (actFM π₁) hop
  have hy_fix : (actFM π₁).toFun (opairAtomFM x₁ x₂) = opairAtomFM x₁ x₂ :=
    (hFunc.2 q hqB).2 _ _ _ _ hpf₁ hpf hop₁ hop
  rw [actFM_opairAtomFM] at hy_fix
  rcases opairAtomFM_inj hy_fix with ⟨hx₁_fix, hx₂_fix⟩
  have hx₁_ne_b : x₁ ≠ b := by
    intro h; subst h; simp [π₁, Perm.swap, hab.symm] at hx₁_fix; exact hab hx₁_fix
  have hx₂_ne_b : x₂ ≠ b := by
    intro h; subst h; simp [π₁, Perm.swap, hab.symm] at hx₂_fix; exact hab hx₂_fix
  -- Step 2: pick fresh c and apply swap b c
  let c := max (b + 1) (max x₁ x₂ + 1)
  have hcE : c ∉ E := fun h => by have := hM c h; omega
  have hcb : c ≠ b := by omega
  have hca : c ≠ a := by omega
  have hx₁_ne_c : x₁ ≠ c := by omega
  have hx₂_ne_c : x₂ ≠ c := by omega
  let π₂ := Perm.swap b c
  have hπ₂_f : (actFM π₂).toFun f = f := Subtype.ext (hE π₂ (fixes_swap hbE hcE))
  have hπ₂_y : (actFM π₂).toFun (opairAtomFM x₁ x₂) = opairAtomFM x₁ x₂ := by
    rw [actFM_opairAtomFM]
    have h1 : π₂.toFun x₁ = x₁ := by simp [π₂, Perm.swap, hx₁_ne_b, hx₁_ne_c]
    have h2 : π₂.toFun x₂ = x₂ := by simp [π₂, Perm.swap, hx₂_ne_b, hx₂_ne_c]
    rw [h1, h2]
  have hπ₂_q : (actFM π₂).toFun q = blockAtomFM a c := by
    change (actFM π₂).toFun (blockAtomFM a b) = blockAtomFM a c
    rw [actFM_blockAtomFM]
    have h1 : π₂.toFun a = a := by simp [π₂, Perm.swap, hab, hca.symm]
    have h2 : π₂.toFun b = c := by simp [π₂, Perm.swap]
    rw [h1, h2]
  have hq'_B : FM.mem (blockAtomFM a c) setB := (mem_setB_iff _).mpr ⟨a, c, hca.symm, rfl⟩
  have hpf₂ : FM.mem ((actFM π₂).toFun pf) f := by
    rw [← hπ₂_f]; exact ((actFM π₂).map_mem pf f).mpr hpf
  have hop₂ : IsOrderedPair FM (blockAtomFM a c) (opairAtomFM x₁ x₂) ((actFM π₂).toFun pf) := by
    rw [← hπ₂_q, ← hπ₂_y]; exact aut_preserves_orderedPair (actFM π₂) hop
  have hq_eq : blockAtomFM a c = q :=
    hInj (blockAtomFM a c) q (opairAtomFM x₁ x₂) ((actFM π₂).toFun pf) pf hq'_B hqB hpf₂ hpf hop₂ hop
  have hmem : FM.mem (opairAtomFM a c) q := by
    rw [← hq_eq]; exact (isUnorderedPair_blockAtomFM a c _).mpr (Or.inl rfl)
  rcases (isUnorderedPair_blockAtomFM a b _).mp hmem with (h | h)
  · rcases opairAtomFM_inj h with ⟨_, hcb'⟩; exact hcb hcb'
  · rcases opairAtomFM_inj h with ⟨hab', _⟩; exact hab hab'

end OMA_mo_413658_Proof

theorem OMA.solution : type_of% @OMA.S_mo_413658.main :=
  ⟨OMA_mo_413658_Proof.ac_implies_pp,
   OMA_mo_413658_Proof.pp_implies_dpp,
   OMA_mo_413658_Proof.aut_fixes_definable,
   ⟨OMA_mo_413658_Proof.FM,
    OMA_mo_413658_Proof.fm_isZermelo,
    OMA_mo_413658_Proof.fm_not_dpp,
    fun hPP => OMA_mo_413658_Proof.fm_not_dpp (OMA_mo_413658_Proof.pp_implies_dpp _ hPP),
    fun hAC => OMA_mo_413658_Proof.fm_not_dpp
      (OMA_mo_413658_Proof.pp_implies_dpp _ (OMA_mo_413658_Proof.ac_implies_pp _ hAC))⟩⟩

