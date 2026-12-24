import OMAStatements.S_mo_152569

open OMA.S_mo_152569

namespace OMA.P_mo_152569

/-! ### Part 1: Visser's finite-level collapse -/

def mapForm {Λ Λ' : Type} (f : Λ → Λ') : Form Λ → Form Λ'
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 t₁ t₂
  | .mem t α X => .mem t (f α) X
  | .imp φ ψ => .imp (mapForm f φ) (mapForm f ψ)
  | .all0 φ => .all0 (mapForm f φ)
  | .all2 α φ => .all2 (f α) (mapForm f φ)

lemma mapForm_liftArith {Λ Λ' : Type} (f : Λ → Λ') :
    ∀ φ : ArithForm, mapForm f (liftArith φ) = liftArith φ
  | .bot => rfl
  | .eq0 _ _ => rfl
  | .imp φ ψ => by
      simp [liftArith, mapForm, mapForm_liftArith f φ, mapForm_liftArith f ψ]
  | .all0 φ => by
      simp [liftArith, mapForm, mapForm_liftArith f φ]

lemma mapForm_liftForm0 {Λ Λ' : Type} (f : Λ → Λ') :
    ∀ (c : Nat) (φ : Form Λ), mapForm f (liftForm0 c φ) = liftForm0 c (mapForm f φ)
  | _, .bot => rfl
  | _, .eq0 _ _ => rfl
  | _, .mem _ _ _ => rfl
  | c, .imp φ ψ => by
      simp [liftForm0, mapForm, mapForm_liftForm0 f c φ, mapForm_liftForm0 f c ψ]
  | c, .all0 φ => by
      simp [liftForm0, mapForm, mapForm_liftForm0 f (c + 1) φ]
  | c, .all2 _ φ => by
      simp [liftForm0, mapForm, mapForm_liftForm0 f c φ]

lemma mapForm_substForm0 {Λ Λ' : Type} (f : Λ → Λ') :
    ∀ (c : Nat) (u : Term) (φ : Form Λ),
      mapForm f (substForm0 c u φ) = substForm0 c u (mapForm f φ)
  | _, _, .bot => rfl
  | _, _, .eq0 _ _ => rfl
  | _, _, .mem _ _ _ => rfl
  | c, u, .imp φ ψ => by
      simp [substForm0, mapForm, mapForm_substForm0 f c u φ, mapForm_substForm0 f c u ψ]
  | c, u, .all0 φ => by
      simp [substForm0, mapForm, mapForm_substForm0 f (c + 1) (liftTerm 0 u) φ]
  | c, u, .all2 _ φ => by
      simp [substForm0, mapForm, mapForm_substForm0 f c u φ]

lemma mapForm_liftForm2 {Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ']
    (f : Λ → Λ') (S : List Λ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∀ (β : Λ) (c : Nat) (φ : Form Λ),
      β ∈ S → (∀ α ∈ formLevels φ, α ∈ S) →
      mapForm f (liftForm2 β c φ) = liftForm2 (f β) c (mapForm f φ)
  | _, _, .bot, _, _ => rfl
  | _, _, .eq0 _ _, _, _ => rfl
  | β, c, .mem t α X, hβ, hφ => by
      have hα : α ∈ S := hφ α (by simp [formLevels])
      have heq : (α = β) ↔ (f α = f β) :=
        ⟨fun h => h ▸ rfl, fun h => hinj α hα β hβ h⟩
      by_cases h : α = β
      · simp [liftForm2, mapForm, h]
      · have hf : f α ≠ f β := fun hf => h (heq.mpr hf)
        simp [liftForm2, mapForm, h, hf]
  | β, c, .imp φ ψ, hβ, hφ => by
      have h1 : ∀ α ∈ formLevels φ, α ∈ S := fun α h => hφ α (by simp [formLevels, h])
      have h2 : ∀ α ∈ formLevels ψ, α ∈ S := fun α h => hφ α (by simp [formLevels, h])
      simp [liftForm2, mapForm, mapForm_liftForm2 f S hinj β c φ hβ h1,
            mapForm_liftForm2 f S hinj β c ψ hβ h2]
  | β, c, .all0 φ, hβ, hφ => by
      simp [liftForm2, mapForm, mapForm_liftForm2 f S hinj β c φ hβ hφ]
  | β, c, .all2 α φ, hβ, hφ => by
      have hα : α ∈ S := hφ α (by simp [formLevels])
      have hφ' : ∀ γ ∈ formLevels φ, γ ∈ S := fun γ h => hφ γ (by simp [formLevels, h])
      have heq : (α = β) ↔ (f α = f β) :=
        ⟨fun h => h ▸ rfl, fun h => hinj α hα β hβ h⟩
      by_cases h : α = β
      · simp [liftForm2, mapForm, h, mapForm_liftForm2 f S hinj β (c + 1) φ hβ hφ']
      · have hf : f α ≠ f β := fun hf => h (heq.mpr hf)
        simp [liftForm2, mapForm, h, hf, mapForm_liftForm2 f S hinj β c φ hβ hφ']

lemma mapForm_substForm2 {Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ']
    (f : Λ → Λ') (S : List Λ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∀ (β : Λ) (c v : Nat) (φ : Form Λ),
      β ∈ S → (∀ α ∈ formLevels φ, α ∈ S) →
      mapForm f (substForm2 β c v φ) = substForm2 (f β) c v (mapForm f φ)
  | _, _, _, .bot, _, _ => rfl
  | _, _, _, .eq0 _ _, _, _ => rfl
  | β, c, v, .mem t α X, hβ, hφ => by
      have hα : α ∈ S := hφ α (by simp [formLevels])
      have heq : (α = β) ↔ (f α = f β) :=
        ⟨fun h => h ▸ rfl, fun h => hinj α hα β hβ h⟩
      by_cases h : α = β
      · simp [substForm2, mapForm, h]
      · have hf : f α ≠ f β := fun hf => h (heq.mpr hf)
        simp [substForm2, mapForm, h, hf]
  | β, c, v, .imp φ ψ, hβ, hφ => by
      have h1 : ∀ α ∈ formLevels φ, α ∈ S := fun α h => hφ α (by simp [formLevels, h])
      have h2 : ∀ α ∈ formLevels ψ, α ∈ S := fun α h => hφ α (by simp [formLevels, h])
      simp [substForm2, mapForm, mapForm_substForm2 f S hinj β c v φ hβ h1,
            mapForm_substForm2 f S hinj β c v ψ hβ h2]
  | β, c, v, .all0 φ, hβ, hφ => by
      simp [substForm2, mapForm, mapForm_substForm2 f S hinj β c v φ hβ hφ]
  | β, c, v, .all2 α φ, hβ, hφ => by
      have hα : α ∈ S := hφ α (by simp [formLevels])
      have hφ' : ∀ γ ∈ formLevels φ, γ ∈ S := fun γ h => hφ γ (by simp [formLevels, h])
      have heq : (α = β) ↔ (f α = f β) :=
        ⟨fun h => h ▸ rfl, fun h => hinj α hα β hβ h⟩
      by_cases h : α = β
      · simp [substForm2, mapForm, h, mapForm_substForm2 f S hinj β (c + 1) (v + 1) φ hβ hφ']
      · have hf : f α ≠ f β := fun hf => h (heq.mpr hf)
        simp [substForm2, mapForm, h, hf, mapForm_substForm2 f S hinj β c v φ hβ hφ']

lemma formLevels_mapForm {Λ Λ' : Type} (f : Λ → Λ') :
    ∀ φ : Form Λ, formLevels (mapForm f φ) = (formLevels φ).map f
  | .bot => rfl
  | .eq0 _ _ => rfl
  | .mem _ _ _ => rfl
  | .imp φ ψ => by simp [mapForm, formLevels, formLevels_mapForm f φ, formLevels_mapForm f ψ]
  | .all0 φ => by simp [mapForm, formLevels, formLevels_mapForm f φ]
  | .all2 _ φ => by simp [mapForm, formLevels, formLevels_mapForm f φ]

lemma levelsBelow_mapForm {Λ : Type} {lt : Λ → Λ → Prop}
    (f : Λ → Nat) (S : List Λ)
    (hord : ∀ x ∈ S, ∀ y ∈ S, lt x y → f x < f y) :
    ∀ (β : Λ) (φ : Form Λ),
      β ∈ S → (∀ α ∈ formLevels φ, α ∈ S) →
      LevelsBelow lt β φ → LevelsBelow (· < ·) (f β) (mapForm f φ)
  | _, .bot, _, _, _ => trivial
  | _, .eq0 _ _, _, _, _ => trivial
  | β, .mem _ α _, hβ, hφ, hlt => hord α (hφ α (by simp [formLevels])) β hβ hlt
  | β, .imp φ ψ, hβ, hφ, ⟨h1, h2⟩ =>
      ⟨levelsBelow_mapForm f S hord β φ hβ (fun α h => hφ α (by simp [formLevels, h])) h1,
       levelsBelow_mapForm f S hord β ψ hβ (fun α h => hφ α (by simp [formLevels, h])) h2⟩
  | β, .all0 φ, hβ, hφ, h => levelsBelow_mapForm f S hord β φ hβ hφ h
  | β, .all2 α φ, hβ, hφ, ⟨hlt, h⟩ =>
      ⟨hord α (hφ α (by simp [formLevels])) β hβ hlt,
       levelsBelow_mapForm f S hord β φ hβ (fun γ h => hφ γ (by simp [formLevels, h])) h⟩

def insertOrd {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (x : Λ) : List Λ → List Λ
  | [] => [x]
  | y :: ys =>
      if lt x y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertOrd lt x ys

def sortDedup {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt] :
    List Λ → List Λ
  | [] => []
  | x :: xs => insertOrd lt x (sortDedup lt xs)

def IsStrictlySorted {Λ : Type} (lt : Λ → Λ → Prop) : List Λ → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, lt x y) ∧ IsStrictlySorted lt xs

lemma mem_insertOrd {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (x z : Λ) : ∀ l : List Λ, z ∈ insertOrd lt x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertOrd]
  | y :: ys => by
      simp only [insertOrd]
      by_cases h1 : lt x y
      · simp [h1]
      · by_cases h2 : x = y
        · subst h2; simp [h1, or_comm, or_left_comm]
        · simp [h1, h2, mem_insertOrd lt x z ys, or_left_comm]

lemma mem_sortDedup {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (z : Λ) : ∀ l : List Λ, z ∈ sortDedup lt l ↔ z ∈ l
  | [] => by simp [sortDedup]
  | x :: xs => by simp [sortDedup, mem_insertOrd, mem_sortDedup lt z xs]

lemma sorted_insertOrd {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (hslo : IsStrictLinearOrder lt) (x : Λ) :
    ∀ l : List Λ, IsStrictlySorted lt l → IsStrictlySorted lt (insertOrd lt x l)
  | [], _ => by simp [insertOrd, IsStrictlySorted]
  | y :: ys, ⟨hy, hys⟩ => by
      simp only [insertOrd]
      by_cases h1 : lt x y
      · simp only [h1, ↓reduceIte, IsStrictlySorted]
        refine ⟨fun z hz => ?_, ⟨hy, hys⟩⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h1
        · exact hslo.2.1 x y z h1 (hy z hz')
      · by_cases h2 : x = y
        · subst h2
          simp only [h1, ↓reduceIte, IsStrictlySorted]
          exact ⟨hy, hys⟩
        · simp only [h1, h2, ↓reduceIte, IsStrictlySorted]
          have hyx : lt y x := by
            rcases hslo.2.2 x y with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact h
          refine ⟨fun z hz => ?_, sorted_insertOrd lt hslo x ys hys⟩
          rcases (mem_insertOrd lt x z ys).mp hz with rfl | hz'
          · exact hyx
          · exact hy z hz'

lemma sorted_sortDedup {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (hslo : IsStrictLinearOrder lt) :
    ∀ l : List Λ, IsStrictlySorted lt (sortDedup lt l)
  | [] => trivial
  | x :: xs => sorted_insertOrd lt hslo x _ (sorted_sortDedup lt hslo xs)

def idxOf {Λ : Type} [DecidableEq Λ] (x : Λ) : List Λ → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else idxOf x ys + 1

lemma idxOf_lt_length {Λ : Type} [DecidableEq Λ] (x : Λ) :
    ∀ l : List Λ, x ∈ l → idxOf x l < l.length
  | [], h => by cases h
  | y :: ys, h => by
      simp only [idxOf, List.length_cons]
      by_cases hxy : x = y
      · simp [hxy]
      · have h' : x ∈ ys := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact absurd rfl hxy
          · exact h'
        have := idxOf_lt_length x ys h'
        simp [hxy]; omega

lemma idxOf_strictMono {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}
    (hslo : IsStrictLinearOrder lt) :
    ∀ l : List Λ, IsStrictlySorted lt l →
      ∀ x ∈ l, ∀ y ∈ l, lt x y → idxOf x l < idxOf y l
  | [], _, _, hx, _, _, _ => by cases hx
  | z :: zs, ⟨hz, hzs⟩, x, hx, y, hy, hlt => by
      simp only [idxOf]
      by_cases hxz : x = z
      · subst hxz
        by_cases hyz : y = x
        · subst hyz; exact absurd hlt (hslo.1 _)
        · simp [hyz]
      · by_cases hyz : y = z
        · subst hyz
          have hx' : x ∈ zs := (List.mem_cons.mp hx).resolve_left hxz
          exact absurd (hslo.2.1 y x y (hz x hx') hlt) (hslo.1 y)
        · have hx' : x ∈ zs := (List.mem_cons.mp hx).resolve_left hxz
          have hy' : y ∈ zs := (List.mem_cons.mp hy).resolve_left hyz
          have := idxOf_strictMono hslo zs hzs x hx' y hy' hlt
          simp [hxz, hyz]; omega

lemma idxOf_inj {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}
    (hslo : IsStrictLinearOrder lt) (l : List Λ) (hs : IsStrictlySorted lt l)
    (x : Λ) (hx : x ∈ l) (y : Λ) (hy : y ∈ l) (heq : idxOf x l = idxOf y l) : x = y := by
  rcases hslo.2.2 x y with h | h | h
  · have := idxOf_strictMono hslo l hs x hx y hy h; omega
  · exact h
  · have := idxOf_strictMono hslo l hs y hy x hx h; omega

def castProof {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {φ ψ : Form Λ}
    (h : φ = ψ) (π : FinProof Λ lt φ) :
    { π' : FinProof Λ lt ψ // proofLevels π' = proofLevels π } :=
  ⟨h ▸ π, by subst h; rfl⟩

def mapProof {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}
    (f : Λ → Nat) (S : List Λ)
    (hord : ∀ x ∈ S, ∀ y ∈ S, lt x y → f x < f y)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∀ {φ : Form Λ} (π : FinProof Λ lt φ),
      (∀ x ∈ proofLevels π, x ∈ S) →
      { π' : FinProof Nat (· < ·) (mapForm f φ) // proofLevels π' = (proofLevels π).map f }
  | _, .axK φ ψ, _ =>
      ⟨.axK (mapForm f φ) (mapForm f ψ), by
        simp [proofLevels, formLevels_mapForm, List.map_append]⟩
  | _, .axS φ ψ χ, _ =>
      ⟨.axS (mapForm f φ) (mapForm f ψ) (mapForm f χ), by
        simp [proofLevels, formLevels_mapForm, List.map_append]⟩
  | _, .axDNE φ, _ =>
      ⟨.axDNE (mapForm f φ), by
        simp [proofLevels, formLevels_mapForm]⟩
  | _, .axAll0Dist φ ψ, _ =>
      ⟨.axAll0Dist (mapForm f φ) (mapForm f ψ), by
        simp [proofLevels, formLevels_mapForm, List.map_append]⟩
  | _, .axAll0Vac φ, _ =>
      let ⟨π', h⟩ := castProof
        (show Form.imp (mapForm f φ) (.all0 (liftForm0 0 (mapForm f φ))) =
              mapForm f (.imp φ (.all0 (liftForm0 0 φ))) by
          simp [mapForm, mapForm_liftForm0])
        (.axAll0Vac (mapForm f φ))
      ⟨π', by simpa [proofLevels, formLevels_mapForm] using h⟩
  | _, .axAll0Inst φ t, _ =>
      let ⟨π', h⟩ := castProof
        (show Form.imp (.all0 (mapForm f φ)) (substForm0 0 t (mapForm f φ)) =
              mapForm f (.imp (.all0 φ) (substForm0 0 t φ)) by
          simp [mapForm, mapForm_substForm0])
        (.axAll0Inst (mapForm f φ) t)
      ⟨π', by simpa [proofLevels, formLevels_mapForm] using h⟩
  | _, .axAll2Dist α φ ψ, _ =>
      ⟨.axAll2Dist (f α) (mapForm f φ) (mapForm f ψ), by
        simp [proofLevels, formLevels_mapForm, List.map_append]⟩
  | _, .axAll2Vac α φ, hsub =>
      have hα : α ∈ S := hsub α (by simp [proofLevels])
      have hφ : ∀ γ ∈ formLevels φ, γ ∈ S := fun γ h => hsub γ (by simp [proofLevels, h])
      have heq := mapForm_liftForm2 f S hinj α 0 φ hα hφ
      let ⟨π', h⟩ := castProof
        (show Form.imp (mapForm f φ) (.all2 (f α) (liftForm2 (f α) 0 (mapForm f φ))) =
              mapForm f (.imp φ (.all2 α (liftForm2 α 0 φ))) by
          simp [mapForm, heq])
        (.axAll2Vac (f α) (mapForm f φ))
      ⟨π', by simpa [proofLevels, formLevels_mapForm] using h⟩
  | _, .axAll2Inst α φ v, hsub =>
      have hα : α ∈ S := hsub α (by simp [proofLevels])
      have hφ : ∀ γ ∈ formLevels φ, γ ∈ S := fun γ h => hsub γ (by simp [proofLevels, h])
      have heq := mapForm_substForm2 f S hinj α 0 v φ hα hφ
      let ⟨π', h⟩ := castProof
        (show Form.imp (.all2 (f α) (mapForm f φ)) (substForm2 (f α) 0 v (mapForm f φ)) =
              mapForm f (.imp (.all2 α φ) (substForm2 α 0 v φ)) by
          simp [mapForm, heq])
        (.axAll2Inst (f α) (mapForm f φ) v)
      ⟨π', by simpa [proofLevels, formLevels_mapForm] using h⟩
  | _, .axEqRefl t, _ => ⟨.axEqRefl t, by simp [proofLevels]⟩
  | _, .axEqSymm t₁ t₂, _ => ⟨.axEqSymm t₁ t₂, by simp [proofLevels]⟩
  | _, .axEqTrans t₁ t₂ t₃, _ => ⟨.axEqTrans t₁ t₂ t₃, by simp [proofLevels]⟩
  | _, .axEqCongSucc t₁ t₂, _ => ⟨.axEqCongSucc t₁ t₂, by simp [proofLevels]⟩
  | _, .axEqCongAdd t₁ t₂ u₁ u₂, _ => ⟨.axEqCongAdd t₁ t₂ u₁ u₂, by simp [proofLevels]⟩
  | _, .axEqCongMul t₁ t₂ u₁ u₂, _ => ⟨.axEqCongMul t₁ t₂ u₁ u₂, by simp [proofLevels]⟩
  | _, .axEqCongMem t₁ t₂ α X, _ => ⟨.axEqCongMem t₁ t₂ (f α) X, by simp [proofLevels]⟩
  | _, .axZeroNeSucc t, _ => ⟨.axZeroNeSucc t, by simp [proofLevels]⟩
  | _, .axSuccInj t₁ t₂, _ => ⟨.axSuccInj t₁ t₂, by simp [proofLevels]⟩
  | _, .axAddZero t, _ => ⟨.axAddZero t, by simp [proofLevels]⟩
  | _, .axAddSucc t₁ t₂, _ => ⟨.axAddSucc t₁ t₂, by simp [proofLevels]⟩
  | _, .axMulZero t, _ => ⟨.axMulZero t, by simp [proofLevels]⟩
  | _, .axMulSucc t₁ t₂, _ => ⟨.axMulSucc t₁ t₂, by simp [proofLevels]⟩
  | _, .axInd φ, _ =>
      let ⟨π', h⟩ := castProof
        (show Form.imp (substForm0 0 .zero (mapForm f φ))
                (.imp (.all0 (.imp (mapForm f φ) (substForm0 0 (.succ (.var 0)) (liftForm0 1 (mapForm f φ)))))
                      (.all0 (mapForm f φ))) =
              mapForm f (.imp (substForm0 0 .zero φ)
                (.imp (.all0 (.imp φ (substForm0 0 (.succ (.var 0)) (liftForm0 1 φ))))
                      (.all0 φ))) by
          simp [mapForm, mapForm_substForm0, mapForm_liftForm0])
        (.axInd (mapForm f φ))
      ⟨π', by simpa [proofLevels, formLevels_mapForm] using h⟩
  | _, .axComp β φ hβ, hsub =>
      have hβS : β ∈ S := hsub β (by simp [proofLevels])
      have hφS : ∀ γ ∈ formLevels φ, γ ∈ S := fun γ h => hsub γ (by simp [proofLevels, h])
      ⟨.axComp (f β) (mapForm f φ) (levelsBelow_mapForm f S hord β φ hβS hφS hβ),
       by simp [proofLevels, formLevels_mapForm]⟩
  | _, .mp π₁ π₂, hsub =>
      let ⟨π₁', h₁⟩ := mapProof f S hord hinj π₁ (fun x hx => hsub x (by simp [proofLevels, hx]))
      let ⟨π₂', h₂⟩ := mapProof f S hord hinj π₂ (fun x hx => hsub x (by simp [proofLevels, hx]))
      ⟨.mp π₁' π₂', by
        show proofLevels π₁' ++ proofLevels π₂' = (proofLevels π₁ ++ proofLevels π₂).map f
        rw [h₁, h₂, List.map_append]⟩
  | _, .gen0 π, hsub =>
      let ⟨π', h⟩ := mapProof f S hord hinj π hsub
      ⟨.gen0 π', by simp [proofLevels, h]⟩
  | _, .gen2 α π, hsub =>
      let ⟨π', h⟩ := mapProof f S hord hinj π (fun x hx => hsub x (by simp [proofLevels, hx]))
      ⟨.gen2 (f α) π', by simp [proofLevels, h]⟩

theorem part1
    (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (hslo : IsStrictLinearOrder lt)
    (φ : ArithForm)
    (π : FinProof Λ lt (liftArith φ)) :
    ∃ (N : Nat) (π' : FinProof Nat (· < ·) (liftArith φ)),
      ∀ k, k ∈ proofLevels π' → k < N := by
  let S := sortDedup lt (proofLevels π)
  let f : Λ → Nat := fun x => idxOf x S
  have hS : IsStrictlySorted lt S := sorted_sortDedup lt hslo (proofLevels π)
  have hord : ∀ x ∈ S, ∀ y ∈ S, lt x y → f x < f y :=
    idxOf_strictMono hslo S hS
  have hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y :=
    idxOf_inj hslo S hS
  have hsub : ∀ x ∈ proofLevels π, x ∈ S :=
    fun x hx => (mem_sortDedup lt x (proofLevels π)).mpr hx
  let ⟨π', hπ'⟩ := mapProof f S hord hinj π hsub
  let ⟨π'', hπ''⟩ := castProof (mapForm_liftArith f φ) π'
  refine ⟨S.length, π'', ?_⟩
  intro k hk
  rw [hπ'', hπ'] at hk
  rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩
  exact idxOf_lt_length x S (hsub x hx)

/-! ### Part 2: Soundness and consistency -/

lemma evalTerm_liftTerm (ρ0 : Nat → Nat) (c v : Nat) :
    ∀ t : Term, evalTerm (shift0 ρ0 c v) (liftTerm c t) = evalTerm ρ0 t
  | .zero => rfl
  | .var n => by
      simp only [liftTerm, shift0]
      by_cases h : n < c
      · simp [evalTerm, shift0, h]
      · have h1 : ¬ (n + 1 < c) := by omega
        have h2 : ¬ (n + 1 = c) := by omega
        simp [evalTerm, shift0, h, h1, h2]
  | .succ t => by simp [liftTerm, evalTerm, evalTerm_liftTerm ρ0 c v t]
  | .add t₁ t₂ => by
      simp [liftTerm, evalTerm, evalTerm_liftTerm ρ0 c v t₁, evalTerm_liftTerm ρ0 c v t₂]
  | .mul t₁ t₂ => by
      simp [liftTerm, evalTerm, evalTerm_liftTerm ρ0 c v t₁, evalTerm_liftTerm ρ0 c v t₂]

lemma evalTerm_substTerm (ρ0 : Nat → Nat) (c : Nat) (u : Term) :
    ∀ t : Term, evalTerm ρ0 (substTerm c u t) = evalTerm (shift0 ρ0 c (evalTerm ρ0 u)) t
  | .zero => rfl
  | .var n => by
      simp only [substTerm, shift0]
      by_cases h1 : n < c
      · simp [evalTerm, shift0, h1]
      · by_cases h2 : n = c
        · simp [evalTerm, shift0, h1, h2]
        · simp [evalTerm, shift0, h1, h2]
  | .succ t => by simp [substTerm, evalTerm, evalTerm_substTerm ρ0 c u t]
  | .add t₁ t₂ => by
      simp [substTerm, evalTerm, evalTerm_substTerm ρ0 c u t₁, evalTerm_substTerm ρ0 c u t₂]
  | .mul t₁ t₂ => by
      simp [substTerm, evalTerm, evalTerm_substTerm ρ0 c u t₁, evalTerm_substTerm ρ0 c u t₂]

lemma shift0_comm (ρ0 : Nat → Nat) (c v w : Nat) :
    shift0 (shift0 ρ0 c v) 0 w = shift0 (shift0 ρ0 0 w) (c + 1) v := by
  funext k
  simp only [shift0]
  by_cases h0 : k = 0
  · subst h0; simp
  · have hpos : ¬ k < 0 := by omega
    by_cases h1 : k - 1 < c
    · have h2 : k < c + 1 := by omega
      simp [h0, hpos, h1, h2]
    · by_cases h2 : k - 1 = c
      · have h3 : ¬ k < c + 1 := by omega
        have h4 : k = c + 1 := by omega
        simp [h0, hpos, h1, h2, h3, h4]
      · have h3 : ¬ k < c + 1 := by omega
        have h4 : k ≠ c + 1 := by omega
        have h5 : k - 1 ≠ 0 := by omega
        simp [h0, hpos, h1, h2, h3, h4, h5]

lemma shift0_subst_lift (ρ0 : Nat → Nat) (c : Nat) (u : Term) (n : Nat) :
    shift0 (shift0 ρ0 0 n) (c + 1) (evalTerm (shift0 ρ0 0 n) (liftTerm 0 u)) =
      shift0 (shift0 ρ0 c (evalTerm ρ0 u)) 0 n := by
  rw [evalTerm_liftTerm, ← shift0_comm]

lemma ramSat_liftForm0 {Λ : Type} [DecidableEq Λ]
    (ρ2 : Λ → Nat → Nat → Prop) :
    ∀ (φ : Form Λ) (ρ0 : Nat → Nat) (c v : Nat),
      RamSat (shift0 ρ0 c v) ρ2 (liftForm0 c φ) ↔ RamSat ρ0 ρ2 φ
  | .bot, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ0, c, v => by
      simp [liftForm0, RamSat, evalTerm_liftTerm]
  | .mem t α X, ρ0, c, v => by
      simp [liftForm0, RamSat, evalTerm_liftTerm]
  | .imp φ ψ, ρ0, c, v => by
      simp [liftForm0, RamSat, ramSat_liftForm0 ρ2 φ ρ0 c v, ramSat_liftForm0 ρ2 ψ ρ0 c v]
  | .all0 φ, ρ0, c, v => by
      constructor
      · intro h n
        have hn := h n
        rw [shift0_comm] at hn
        exact (ramSat_liftForm0 ρ2 φ (shift0 ρ0 0 n) (c + 1) v).mp hn
      · intro h n
        have hn := (ramSat_liftForm0 ρ2 φ (shift0 ρ0 0 n) (c + 1) v).mpr (h n)
        rwa [← shift0_comm] at hn
  | .all2 α φ, ρ0, c, v => by
      simp [liftForm0, RamSat]
      exact forall_congr' (fun X => ramSat_liftForm0 (shift2 ρ2 α 0 X) φ ρ0 c v)

lemma ramSat_substForm0 {Λ : Type} [DecidableEq Λ]
    (ρ2 : Λ → Nat → Nat → Prop) :
    ∀ (φ : Form Λ) (ρ0 : Nat → Nat) (c : Nat) (u : Term),
      RamSat ρ0 ρ2 (substForm0 c u φ) ↔ RamSat (shift0 ρ0 c (evalTerm ρ0 u)) ρ2 φ
  | .bot, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ0, c, u => by
      simp [substForm0, RamSat, evalTerm_substTerm]
  | .mem t α X, ρ0, c, u => by
      simp [substForm0, RamSat, evalTerm_substTerm]
  | .imp φ ψ, ρ0, c, u => by
      simp [substForm0, RamSat, ramSat_substForm0 ρ2 φ ρ0 c u, ramSat_substForm0 ρ2 ψ ρ0 c u]
  | .all0 φ, ρ0, c, u => by
      constructor
      · intro h n
        have hn := (ramSat_substForm0 ρ2 φ (shift0 ρ0 0 n) (c + 1) (liftTerm 0 u)).mp (h n)
        rwa [shift0_subst_lift] at hn
      · intro h n
        have hn := h n
        rw [← shift0_subst_lift] at hn
        exact (ramSat_substForm0 ρ2 φ (shift0 ρ0 0 n) (c + 1) (liftTerm 0 u)).mpr hn
  | .all2 α φ, ρ0, c, u => by
      simp [substForm0, RamSat]
      exact forall_congr' (fun X => ramSat_substForm0 (shift2 ρ2 α 0 X) φ ρ0 c u)

lemma shift2_comm {Λ : Type} [DecidableEq Λ]
    (ρ2 : Λ → Nat → Nat → Prop) (α β : Λ) (c : Nat) (X Y : Nat → Prop) :
    shift2 (shift2 ρ2 β c X) α 0 Y =
      shift2 (shift2 ρ2 α 0 Y) β (if α = β then c + 1 else c) X := by
  funext γ k
  by_cases hγβ : γ = β
  · subst hγβ
    by_cases hαβ : α = γ
    · subst hαβ
      simp only [shift2, ↓reduceIte]
      by_cases h0 : k = 0
      · subst h0; simp
      · have hpos : ¬ k < 0 := by omega
        by_cases h1 : k - 1 < c
        · have h2 : k < c + 1 := by omega
          simp [h0, hpos, h1, h2]
        · by_cases h2 : k - 1 = c
          · have h3 : ¬ k < c + 1 := by omega
            have h4 : k = c + 1 := by omega
            simp [h0, hpos, h1, h2, h3, h4]
          · have h3 : ¬ k < c + 1 := by omega
            have h4 : k ≠ c + 1 := by omega
            have h5 : k - 1 ≠ 0 := by omega
            simp [h0, hpos, h1, h2, h3, h4, h5]
    · simp [shift2, hαβ, Ne.symm hαβ]
  · by_cases hγα : γ = α
    · subst hγα
      simp [shift2, hγβ, Ne.symm hγβ]
    · simp [shift2, hγβ, hγα]

lemma ramSat_liftForm2 {Λ : Type} [DecidableEq Λ] (β : Λ) :
    ∀ (φ : Form Λ) (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop) (c : Nat) (X : Nat → Prop),
      RamSat ρ0 (shift2 ρ2 β c X) (liftForm2 β c φ) ↔ RamSat ρ0 ρ2 φ
  | .bot, _, _, _, _ => Iff.rfl
  | .eq0 _ _, _, _, _, _ => Iff.rfl
  | .mem t α n, ρ0, ρ2, c, X => by
      by_cases h : α = β
      · subst h
        simp only [liftForm2, RamSat, shift2, liftIdx, ↓reduceIte]
        by_cases hn : n < c
        · simp [hn]
        · have h1 : ¬ n + 1 < c := by omega
          have h2 : ¬ n + 1 = c := by omega
          simp [hn, h1, h2]
      · simp [liftForm2, RamSat, shift2, h]
  | .imp φ ψ, ρ0, ρ2, c, X => by
      simp [liftForm2, RamSat, ramSat_liftForm2 β φ ρ0 ρ2 c X, ramSat_liftForm2 β ψ ρ0 ρ2 c X]
  | .all0 φ, ρ0, ρ2, c, X => by
      simp [liftForm2, RamSat]
      exact forall_congr' (fun n => ramSat_liftForm2 β φ (shift0 ρ0 0 n) ρ2 c X)
  | .all2 α φ, ρ0, ρ2, c, X => by
      simp only [liftForm2, RamSat]
      refine forall_congr' (fun Y => ?_)
      rw [shift2_comm]
      exact ramSat_liftForm2 β φ ρ0 (shift2 ρ2 α 0 Y) (if α = β then c + 1 else c) X

lemma ramSat_substForm2 {Λ : Type} [DecidableEq Λ] (β : Λ) :
    ∀ (φ : Form Λ) (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop) (c v : Nat),
      RamSat ρ0 ρ2 (substForm2 β c v φ) ↔ RamSat ρ0 (shift2 ρ2 β c (ρ2 β v)) φ
  | .bot, _, _, _, _ => Iff.rfl
  | .eq0 _ _, _, _, _, _ => Iff.rfl
  | .mem t α n, ρ0, ρ2, c, v => by
      by_cases h : α = β
      · subst h
        simp only [substForm2, RamSat, shift2, substIdx, ↓reduceIte]
        by_cases h1 : n < c
        · simp [h1]
        · by_cases h2 : n = c
          · simp [h1, h2]
          · simp [h1, h2]
      · simp [substForm2, RamSat, shift2, h]
  | .imp φ ψ, ρ0, ρ2, c, v => by
      simp [substForm2, RamSat, ramSat_substForm2 β φ ρ0 ρ2 c v, ramSat_substForm2 β ψ ρ0 ρ2 c v]
  | .all0 φ, ρ0, ρ2, c, v => by
      simp [substForm2, RamSat]
      exact forall_congr' (fun n => ramSat_substForm2 β φ (shift0 ρ0 0 n) ρ2 c v)
  | .all2 α φ, ρ0, ρ2, c, v => by
      by_cases h : α = β
      · subst h
        simp only [substForm2, RamSat, ↓reduceIte]
        refine forall_congr' (fun Y => ?_)
        have hstep := ramSat_substForm2 α φ ρ0 (shift2 ρ2 α 0 Y) (c + 1) (v + 1)
        have hval : shift2 ρ2 α 0 Y α (v + 1) = ρ2 α v := by simp [shift2]
        rw [hval] at hstep
        have hc : shift2 (shift2 ρ2 α 0 Y) α (c + 1) (ρ2 α v) =
            shift2 (shift2 ρ2 α c (ρ2 α v)) α 0 Y := by
          simpa using (shift2_comm ρ2 α α c (ρ2 α v) Y).symm
        rwa [hc] at hstep
      · simp only [substForm2, RamSat, h, ↓reduceIte]
        refine forall_congr' (fun Y => ?_)
        have hstep := ramSat_substForm2 β φ ρ0 (shift2 ρ2 α 0 Y) c v
        have hval : shift2 ρ2 α 0 Y β v = ρ2 β v := by simp [shift2, Ne.symm h]
        rw [hval] at hstep
        have hc : shift2 (shift2 ρ2 α 0 Y) β c (ρ2 β v) =
            shift2 (shift2 ρ2 β c (ρ2 β v)) α 0 Y := by
          simpa [h] using (shift2_comm ρ2 α β c (ρ2 β v) Y).symm
        rwa [hc] at hstep

lemma ramSat_levelsBelow_irrel {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}
    (hslo : IsStrictLinearOrder lt) (β : Λ) :
    ∀ (φ : Form Λ) (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop) (c : Nat) (X : Nat → Prop),
      LevelsBelow lt β φ → (RamSat ρ0 (shift2 ρ2 β c X) φ ↔ RamSat ρ0 ρ2 φ)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .eq0 _ _, _, _, _, _, _ => Iff.rfl
  | .mem _ α _, _, _, _, _, hlt => by
      have hne : α ≠ β := fun h => hslo.1 β (h ▸ hlt)
      simp [RamSat, shift2, hne]
  | .imp φ ψ, ρ0, ρ2, c, X, ⟨h1, h2⟩ => by
      simp [RamSat, ramSat_levelsBelow_irrel hslo β φ ρ0 ρ2 c X h1,
            ramSat_levelsBelow_irrel hslo β ψ ρ0 ρ2 c X h2]
  | .all0 φ, ρ0, ρ2, c, X, h => by
      simp [RamSat]
      exact forall_congr' (fun n => ramSat_levelsBelow_irrel hslo β φ (shift0 ρ0 0 n) ρ2 c X h)
  | .all2 α φ, ρ0, ρ2, c, X, ⟨hlt, h⟩ => by
      have hne : α ≠ β := fun he => hslo.1 β (he ▸ hlt)
      simp only [RamSat]
      refine forall_congr' (fun Y => ?_)
      have hc : shift2 (shift2 ρ2 β c X) α 0 Y =
          shift2 (shift2 ρ2 α 0 Y) β c X := by
        simpa [hne] using shift2_comm ρ2 α β c X Y
      rw [hc]
      exact ramSat_levelsBelow_irrel hslo β φ ρ0 (shift2 ρ2 α 0 Y) c X h

lemma evalTerm_numeral (ρ0 : Nat → Nat) : ∀ n : Nat, evalTerm ρ0 (numeral n) = n
  | 0 => rfl
  | n + 1 => by simp [numeral, evalTerm, evalTerm_numeral ρ0 n]

lemma finSound {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}
    (hslo : IsStrictLinearOrder lt) :
    ∀ {φ : Form Λ}, FinProof Λ lt φ →
      ∀ (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ0 ρ2 φ
  | _, .axK _ _, _, _ => fun h1 _ => h1
  | _, .axS _ _ _, _, _ => fun h1 h2 h3 => h1 h3 (h2 h3)
  | _, .axDNE _, _, _ => fun h => Classical.byContradiction (fun hn => h hn)
  | _, .axAll0Dist _ _, _, _ => fun h1 h2 n => h1 n (h2 n)
  | _, .axAll0Vac φ, ρ0, ρ2 => fun h n => (ramSat_liftForm0 ρ2 φ ρ0 0 n).mpr h
  | _, .axAll0Inst φ t, ρ0, ρ2 => fun h =>
      (ramSat_substForm0 ρ2 φ ρ0 0 t).mpr (h (evalTerm ρ0 t))
  | _, .axAll2Dist _ _ _, _, _ => fun h1 h2 X => h1 X (h2 X)
  | _, .axAll2Vac α φ, ρ0, ρ2 => fun h X => (ramSat_liftForm2 α φ ρ0 ρ2 0 X).mpr h
  | _, .axAll2Inst α φ v, ρ0, ρ2 => fun h =>
      (ramSat_substForm2 α φ ρ0 ρ2 0 v).mpr (h (ρ2 α v))
  | _, .axEqRefl _, _, _ => rfl
  | _, .axEqSymm _ _, _, _ => fun h => h.symm
  | _, .axEqTrans _ _ _, _, _ => fun h1 h2 => h1.trans h2
  | _, .axEqCongSucc _ _, _, _ => fun h => by simp [RamSat, evalTerm] at h ⊢; omega
  | _, .axEqCongAdd _ _ _ _, _, _ => fun h1 h2 => by simp [RamSat, evalTerm] at h1 h2 ⊢; omega
  | _, .axEqCongMul _ _ _ _, _, _ => fun h1 h2 => by simp [RamSat, evalTerm] at h1 h2 ⊢; rw [h1, h2]
  | _, .axEqCongMem _ _ _ _, _, _ => fun h1 h2 => by
      simp only [RamSat] at h1 h2 ⊢
      rwa [← h1]
  | _, .axZeroNeSucc _, _, _ => fun h => by simp [RamSat, evalTerm] at h
  | _, .axSuccInj _ _, _, _ => fun h => by simp [RamSat, evalTerm] at h ⊢; omega
  | _, .axAddZero _, _, _ => by simp [RamSat, evalTerm]
  | _, .axAddSucc _ _, _, _ => by simp [RamSat, evalTerm]; omega
  | _, .axMulZero _, _, _ => by simp [RamSat, evalTerm]
  | _, .axMulSucc _ _, _, _ => by simp [RamSat, evalTerm, Nat.mul_succ]
  | _, .axInd φ, ρ0, ρ2 => fun h0 hs n => by
      induction n with
      | zero =>
          have := (ramSat_substForm0 ρ2 φ ρ0 0 .zero).mp h0
          simpa [evalTerm] using this
      | succ k ih =>
          have hstep := hs k ih
          rw [ramSat_substForm0] at hstep
          have heval : evalTerm (shift0 ρ0 0 k) (.succ (.var 0)) = k + 1 := by
            simp [evalTerm, shift0]
          rw [heval] at hstep
          have hshift : shift0 (shift0 ρ0 0 k) 0 (k + 1) = shift0 (shift0 ρ0 0 (k + 1)) 1 k := by
            simpa using shift0_comm ρ0 0 k (k + 1)
          rw [hshift] at hstep
          exact (ramSat_liftForm0 ρ2 φ (shift0 ρ0 0 (k + 1)) 1 k).mp hstep
  | _, .axComp β φ hβ, ρ0, ρ2 => by
      intro hall
      let X : Nat → Prop := fun n => RamSat (shift0 ρ0 0 n) ρ2 φ
      refine hall X ?_
      intro n
      have hirr := ramSat_levelsBelow_irrel hslo β φ (shift0 ρ0 0 n) ρ2 0 X hβ
      have hmem : RamSat (shift0 ρ0 0 n) (shift2 ρ2 β 0 X) (.mem (.var 0) β 0) ↔ X n := by
        simp [RamSat, shift2, shift0, evalTerm]
      intro hpair
      exact hpair
        (fun hm => hirr.mpr (hmem.mp hm))
        (fun hp => hmem.mpr (hirr.mp hp))
  | _, .mp π₁ π₂, ρ0, ρ2 =>
      finSound hslo π₁ ρ0 ρ2 (finSound hslo π₂ ρ0 ρ2)
  | _, .gen0 π, ρ0, ρ2 => fun n =>
      finSound hslo π (shift0 ρ0 0 n) ρ2
  | _, .gen2 α π, ρ0, ρ2 => fun X =>
      finSound hslo π ρ0 (shift2 ρ2 α 0 X)

lemma omegaSound {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}
    (hslo : IsStrictLinearOrder lt) :
    ∀ {φ : Form Λ}, OmegaProof Λ lt φ →
      ∀ (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ0 ρ2 φ
  | _, .ofFin π, ρ0, ρ2 => finSound hslo π ρ0 ρ2
  | _, .mp π₁ π₂, ρ0, ρ2 =>
      omegaSound hslo π₁ ρ0 ρ2 (omegaSound hslo π₂ ρ0 ρ2)
  | _, .gen0 π, ρ0, ρ2 => fun n =>
      omegaSound hslo π (shift0 ρ0 0 n) ρ2
  | _, .gen2 α π, ρ0, ρ2 => fun X =>
      omegaSound hslo π ρ0 (shift2 ρ2 α 0 X)
  | _, .omegaRule φ f, ρ0, ρ2 => fun n => by
      have hn := omegaSound hslo (f n) ρ0 ρ2
      rw [ramSat_substForm0, evalTerm_numeral] at hn
      exact hn

/-! ### Part 3: Arithmetic completeness of the ω-rule -/

lemma ramSat_liftArith {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) :
    ∀ (φ : ArithForm) (ρ0 : Nat → Nat),
      RamSat ρ0 ρ2 (liftArith φ) ↔ evalArith ρ0 φ
  | .bot, _ => Iff.rfl
  | .eq0 _ _, _ => Iff.rfl
  | .imp φ ψ, ρ0 => by
      simp [liftArith, RamSat, evalArith,
            ramSat_liftArith ρ2 φ ρ0, ramSat_liftArith ρ2 ψ ρ0]
  | .all0 φ, ρ0 => by
      simp only [liftArith, RamSat, evalArith]
      refine forall_congr' (fun n => ?_)
      have hρ : shift0 ρ0 0 n = fun k => if k = 0 then n else ρ0 (k - 1) := by
        funext k; simp [shift0]
      rw [hρ]
      exact ramSat_liftArith ρ2 φ _

def impId {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} (φ : Form Λ) :
    FinProof Λ lt (.imp φ φ) :=
  .mp (.mp (.axS φ (.imp φ φ) φ) (.axK φ (.imp φ φ))) (.axK φ φ)

def impComp {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {φ ψ χ : Form Λ}
    (h1 : FinProof Λ lt (.imp ψ χ)) (h2 : FinProof Λ lt (.imp φ ψ)) :
    FinProof Λ lt (.imp φ χ) :=
  .mp (.mp (.axS φ ψ χ) (.mp (.axK (.imp ψ χ) φ) h1)) h2

def exFalso {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} (φ : Form Λ) :
    FinProof Λ lt (.imp .bot φ) :=
  impComp (.axDNE φ) (.axK .bot (fNot φ))

def oImpComp {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {φ ψ χ : Form Λ}
    (h1 : OmegaProof Λ lt (.imp ψ χ)) (h2 : OmegaProof Λ lt (.imp φ ψ)) :
    OmegaProof Λ lt (.imp φ χ) :=
  .mp (.mp (.ofFin (.axS φ ψ χ)) (.mp (.ofFin (.axK (.imp ψ χ) φ)) h1)) h2

def oNotImpOfPosNeg {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {φ ψ : Form Λ}
    (hφ : OmegaProof Λ lt φ) (hnψ : OmegaProof Λ lt (fNot ψ)) :
    OmegaProof Λ lt (fNot (.imp φ ψ)) :=
  .mp (.mp (.ofFin (.axS (.imp φ ψ) ψ .bot))
           (.mp (.ofFin (.axK (fNot ψ) (.imp φ ψ))) hnψ))
      (.mp (.mp (.ofFin (.axS (.imp φ ψ) φ ψ))
                (.ofFin (impId (.imp φ ψ))))
           (.mp (.ofFin (.axK φ (.imp φ ψ))) hφ))

def finEqTrans {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {t₁ t₂ t₃ : Term}
    (h1 : FinProof Λ lt (.eq0 t₁ t₂)) (h2 : FinProof Λ lt (.eq0 t₂ t₃)) :
    FinProof Λ lt (.eq0 t₁ t₃) :=
  .mp (.mp (.axEqTrans t₁ t₂ t₃) h1) h2

def finEqCongSucc {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {t₁ t₂ : Term}
    (h : FinProof Λ lt (.eq0 t₁ t₂)) :
    FinProof Λ lt (.eq0 (.succ t₁) (.succ t₂)) :=
  .mp (.axEqCongSucc t₁ t₂) h

def finEqCongAdd {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {t₁ t₂ u₁ u₂ : Term}
    (h1 : FinProof Λ lt (.eq0 t₁ t₂)) (h2 : FinProof Λ lt (.eq0 u₁ u₂)) :
    FinProof Λ lt (.eq0 (.add t₁ u₁) (.add t₂ u₂)) :=
  .mp (.mp (.axEqCongAdd t₁ t₂ u₁ u₂) h1) h2

def finEqCongMul {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} {t₁ t₂ u₁ u₂ : Term}
    (h1 : FinProof Λ lt (.eq0 t₁ t₂)) (h2 : FinProof Λ lt (.eq0 u₁ u₂)) :
    FinProof Λ lt (.eq0 (.mul t₁ u₁) (.mul t₂ u₂)) :=
  .mp (.mp (.axEqCongMul t₁ t₂ u₁ u₂) h1) h2

def addNumeral {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} (m : Nat) :
    ∀ n : Nat, FinProof Λ lt (.eq0 (.add (numeral m) (numeral n)) (numeral (m + n)))
  | 0 => .axAddZero (numeral m)
  | n + 1 => finEqTrans (.axAddSucc (numeral m) (numeral n)) (finEqCongSucc (addNumeral m n))

def mulNumeral {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} (m : Nat) :
    ∀ n : Nat, FinProof Λ lt (.eq0 (.mul (numeral m) (numeral n)) (numeral (m * n)))
  | 0 => .axMulZero (numeral m)
  | n + 1 =>
      finEqTrans (.axMulSucc (numeral m) (numeral n))
        (finEqTrans (finEqCongAdd (mulNumeral m n) (.axEqRefl (numeral m)))
          (addNumeral (m * n) m))

def numeralNe {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} :
    ∀ m n : Nat, m ≠ n → FinProof Λ lt (fNot (.eq0 (numeral m) (numeral n)))
  | 0, 0, h => absurd rfl h
  | 0, n + 1, _ => .axZeroNeSucc (numeral n)
  | m + 1, 0, _ => impComp (.axZeroNeSucc (numeral m)) (.axEqSymm (numeral (m + 1)) .zero)
  | m + 1, n + 1, h =>
      impComp (numeralNe m n (fun he => h (congrArg Nat.succ he)))
        (.axSuccInj (numeral m) (numeral n))

def substTermFrom (d : Nat) (σ : Nat → Nat) : Term → Term
  | .zero => .zero
  | .var k => if k < d then .var k else numeral (σ (k - d))
  | .succ t => .succ (substTermFrom d σ t)
  | .add t₁ t₂ => .add (substTermFrom d σ t₁) (substTermFrom d σ t₂)
  | .mul t₁ t₂ => .mul (substTermFrom d σ t₁) (substTermFrom d σ t₂)

def substArithFrom (d : Nat) (σ : Nat → Nat) : ArithForm → ArithForm
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 (substTermFrom d σ t₁) (substTermFrom d σ t₂)
  | .imp φ ψ => .imp (substArithFrom d σ φ) (substArithFrom d σ ψ)
  | .all0 φ => .all0 (substArithFrom (d + 1) σ φ)

lemma liftTerm_numeral (c n : Nat) : liftTerm c (numeral n) = numeral n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, liftTerm, ih]

lemma substTerm_numeral (c : Nat) (u : Term) (n : Nat) :
    substTerm c u (numeral n) = numeral n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, substTerm, ih]

lemma substTerm_substTermFrom (d : Nat) (σ : Nat → Nat) (n : Nat) :
    ∀ t : Term,
      substTerm d (numeral n) (substTermFrom (d + 1) σ t) =
        substTermFrom d (shift0 σ 0 n) t
  | .zero => rfl
  | .var k => by
      simp only [substTermFrom]
      by_cases h1 : k < d
      · have h2 : k < d + 1 := by omega
        simp [h1, h2, substTerm]
      · by_cases h2 : k = d
        · subst h2
          simp [substTerm, shift0]
        · have h3 : ¬ k < d + 1 := by omega
          have h4 : k - d ≠ 0 := by omega
          have h5 : k - (d + 1) = k - d - 1 := by omega
          simp [h1, h2, h3, h4, h5, substTerm_numeral, shift0]
  | .succ t => by simp [substTermFrom, substTerm, substTerm_substTermFrom d σ n t]
  | .add t₁ t₂ => by
      simp [substTermFrom, substTerm,
            substTerm_substTermFrom d σ n t₁, substTerm_substTermFrom d σ n t₂]
  | .mul t₁ t₂ => by
      simp [substTermFrom, substTerm,
            substTerm_substTermFrom d σ n t₁, substTerm_substTermFrom d σ n t₂]

lemma substForm0_substArithFrom {Λ : Type} (σ : Nat → Nat) (n : Nat) :
    ∀ (φ : ArithForm) (d : Nat),
      substForm0 d (numeral n) (@liftArith Λ (substArithFrom (d + 1) σ φ)) =
        @liftArith Λ (substArithFrom d (shift0 σ 0 n) φ)
  | .bot, _ => rfl
  | .eq0 t₁ t₂, d => by
      simp [substArithFrom, liftArith, substForm0, substTerm_substTermFrom]
  | .imp φ ψ, d => by
      simp [substArithFrom, liftArith, substForm0,
            substForm0_substArithFrom σ n φ d, substForm0_substArithFrom σ n ψ d]
  | .all0 φ, d => by
      simp only [substArithFrom, liftArith, substForm0, liftTerm_numeral]
      rw [substForm0_substArithFrom σ n φ (d + 1)]

lemma substTermFrom_closed (σ : Nat → Nat) :
    ∀ (d : Nat) (t : Term), TermClosedBelow d t → substTermFrom d σ t = t
  | _, .zero, _ => rfl
  | d, .var k, h => by simp [TermClosedBelow] at h; simp [substTermFrom, h]
  | d, .succ t, h => by simp [substTermFrom, substTermFrom_closed σ d t h]
  | d, .add t₁ t₂, ⟨h1, h2⟩ => by
      simp [substTermFrom, substTermFrom_closed σ d t₁ h1, substTermFrom_closed σ d t₂ h2]
  | d, .mul t₁ t₂, ⟨h1, h2⟩ => by
      simp [substTermFrom, substTermFrom_closed σ d t₁ h1, substTermFrom_closed σ d t₂ h2]

lemma substArithFrom_closed (σ : Nat → Nat) :
    ∀ (d : Nat) (φ : ArithForm), ArithClosedBelow d φ → substArithFrom d σ φ = φ
  | _, .bot, _ => rfl
  | d, .eq0 t₁ t₂, ⟨h1, h2⟩ => by
      simp [substArithFrom, substTermFrom_closed σ d t₁ h1, substTermFrom_closed σ d t₂ h2]
  | d, .imp φ ψ, ⟨h1, h2⟩ => by
      simp [substArithFrom, substArithFrom_closed σ d φ h1, substArithFrom_closed σ d ψ h2]
  | d, .all0 φ, h => by
      simp [substArithFrom, substArithFrom_closed σ (d + 1) φ h]

def evalTermProof {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} (σ : Nat → Nat) :
    ∀ t : Term, FinProof Λ lt (.eq0 (substTermFrom 0 σ t) (numeral (evalTerm σ t)))
  | .zero => .axEqRefl .zero
  | .var k => .axEqRefl (numeral (σ k))
  | .succ t => finEqCongSucc (evalTermProof σ t)
  | .add t₁ t₂ =>
      finEqTrans (finEqCongAdd (evalTermProof σ t₁) (evalTermProof σ t₂))
        (addNumeral (evalTerm σ t₁) (evalTerm σ t₂))
  | .mul t₁ t₂ =>
      finEqTrans (finEqCongMul (evalTermProof σ t₁) (evalTermProof σ t₂))
        (mulNumeral (evalTerm σ t₁) (evalTerm σ t₂))

noncomputable def arithComplete {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop} :
    ∀ (φ : ArithForm) (σ : Nat → Nat),
      (evalArith σ φ → OmegaProof Λ lt (liftArith (substArithFrom 0 σ φ))) ×
      (¬ evalArith σ φ → OmegaProof Λ lt (fNot (liftArith (substArithFrom 0 σ φ))))
  | .bot, _ =>
      (fun h => False.elim h, fun _ => .ofFin (impId .bot))
  | .eq0 t₁ t₂, σ =>
      (fun he =>
          let h1 : FinProof Λ lt (.eq0 (substTermFrom 0 σ t₁) (numeral (evalTerm σ t₁))) :=
            evalTermProof σ t₁
          let h2 : FinProof Λ lt (.eq0 (substTermFrom 0 σ t₂) (numeral (evalTerm σ t₂))) :=
            evalTermProof σ t₂
          let h2s : FinProof Λ lt (.eq0 (numeral (evalTerm σ t₁)) (substTermFrom 0 σ t₂)) := by
            have he' : evalTerm σ t₁ = evalTerm σ t₂ := he
            rw [he']
            exact .mp (.axEqSymm _ _) h2
          .ofFin (finEqTrans h1 h2s),
       fun hne =>
          let h1 : FinProof Λ lt (.eq0 (substTermFrom 0 σ t₁) (numeral (evalTerm σ t₁))) :=
            evalTermProof σ t₁
          let h2 : FinProof Λ lt (.eq0 (substTermFrom 0 σ t₂) (numeral (evalTerm σ t₂))) :=
            evalTermProof σ t₂
          let h1s : FinProof Λ lt (.eq0 (numeral (evalTerm σ t₁)) (substTermFrom 0 σ t₁)) :=
            .mp (.axEqSymm _ _) h1
          let hred : FinProof Λ lt (.imp (.eq0 (substTermFrom 0 σ t₁) (substTermFrom 0 σ t₂))
              (.eq0 (numeral (evalTerm σ t₁)) (numeral (evalTerm σ t₂)))) :=
            let a := substTermFrom 0 σ t₁
            let b := substTermFrom 0 σ t₂
            let n₁ := numeral (evalTerm σ t₁)
            let n₂ := numeral (evalTerm σ t₂)
            let p1 : FinProof Λ lt (.imp (.eq0 a b) (.eq0 n₁ b)) :=
              .mp (.axEqTrans n₁ a b) h1s
            let p2 : FinProof Λ lt (.imp (.eq0 n₁ b) (.eq0 n₁ n₂)) :=
              .mp (.mp (.axS (.eq0 n₁ b) (.eq0 b n₂) (.eq0 n₁ n₂))
                       (.axEqTrans n₁ b n₂))
                  (.mp (.axK (.eq0 b n₂) (.eq0 n₁ b)) h2)
            impComp p2 p1
          .ofFin (impComp (numeralNe (evalTerm σ t₁) (evalTerm σ t₂) hne) hred))
  | .imp φ ψ, σ =>
      let ⟨ihφP, ihφN⟩ := arithComplete φ σ
      let ⟨ihψP, ihψN⟩ := arithComplete ψ σ
      (fun h =>
          match Classical.propDecidable (evalArith σ φ) with
          | isTrue hφ => .mp (.ofFin (.axK _ _)) (ihψP (h hφ))
          | isFalse hφ => oImpComp (.ofFin (exFalso _)) (ihφN hφ),
       fun h =>
          let hφ : evalArith σ φ := Classical.byContradiction (fun hn => h (fun hp => absurd hp hn))
          let hnψ : ¬ evalArith σ ψ := fun hψ => h (fun _ => hψ)
          oNotImpOfPosNeg (ihφP hφ) (ihψN hnψ))
  | .all0 φ, σ =>
      (fun h =>
          .omegaRule (liftArith (substArithFrom 1 σ φ)) (fun n => by
            rw [substForm0_substArithFrom σ n φ 0]
            have hshift : evalArith (shift0 σ 0 n) φ := by
              have hρ : (fun k => if k = 0 then n else σ (k - 1)) = shift0 σ 0 n := by
                funext k; simp [shift0]
              have hn := h n
              rwa [hρ] at hn
            exact (arithComplete φ (shift0 σ 0 n)).1 hshift),
       fun h =>
          let hex : ∃ n, ¬ evalArith (shift0 σ 0 n) φ :=
            Classical.byContradiction (fun hno => h (fun n => by
              have hρ : (fun k => if k = 0 then n else σ (k - 1)) = shift0 σ 0 n := by
                funext k; simp [shift0]
              rw [hρ]
              exact Classical.byContradiction (fun hn => hno ⟨n, hn⟩)))
          let n := Classical.choose hex
          let hn := Classical.choose_spec hex
          have hneg : OmegaProof Λ lt (fNot (liftArith (substArithFrom 0 (shift0 σ 0 n) φ))) :=
            (arithComplete φ (shift0 σ 0 n)).2 hn
          have hneg' : OmegaProof Λ lt
              (fNot (substForm0 0 (numeral n) (liftArith (substArithFrom 1 σ φ)))) := by
            rwa [substForm0_substArithFrom σ n φ 0]
          have hinst : OmegaProof Λ lt
              (.imp (.all0 (liftArith (substArithFrom 1 σ φ)))
                    (substForm0 0 (numeral n) (liftArith (substArithFrom 1 σ φ)))) :=
            .ofFin (.axAll0Inst (liftArith (substArithFrom 1 σ φ)) (numeral n))
          oImpComp hneg' hinst)

/-! ### Part 4: Unbounded level aggregation -/

def levelBranch (n : Nat) :
    FinProof Nat (· < ·) (substForm0 0 (numeral n) (.eq0 (.var 0) (.var 0))) :=
  .mp (.mp (.axK (.eq0 (numeral n) (numeral n))
                 (fEx2 n (.all0 (fIff (.mem (.var 0) n 0) .bot))))
           (.axEqRefl (numeral n)))
      (.axComp n .bot trivial)

lemma usesLevel_branch (n : Nat) :
    UsesLevel n (OmegaProof.ofFin (levelBranch n)) := by
  simp [UsesLevel, levelBranch, proofLevels]

end OMA.P_mo_152569

theorem OMA.solution : type_of% @OMA.S_mo_152569.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ _ lt _ hslo φ π
    exact OMA.P_mo_152569.part1 Λ lt hslo φ π
  · intro Λ _ lt hslo φ π ρ0 ρ2
    exact OMA.P_mo_152569.omegaSound hslo π ρ0 ρ2
  · intro Λ _ lt hslo
    exact ⟨fun π => OMA.P_mo_152569.omegaSound hslo π (fun _ => 0) (fun _ _ _ => False),
           fun π => OMA.P_mo_152569.finSound hslo π (fun _ => 0) (fun _ _ _ => False)⟩
  · intro Λ _ lt hslo φ hcl
    constructor
    · rintro ⟨π⟩
      exact (OMA.P_mo_152569.ramSat_liftArith (Λ := Λ) (fun _ _ _ => False) φ (fun _ => 0)).mp
        (OMA.P_mo_152569.omegaSound hslo π (fun _ => 0) (fun _ _ _ => False))
    · intro he
      have hπ := (OMA.P_mo_152569.arithComplete (Λ := Λ) (lt := lt) φ (fun _ => 0)).1 he
      rw [OMA.P_mo_152569.substArithFrom_closed (fun _ => 0) 0 φ hcl] at hπ
      exact ⟨hπ⟩
  · refine ⟨.all0 (.eq0 (.var 0) (.var 0)),
            .omegaRule (.eq0 (.var 0) (.var 0)) (fun n => .ofFin (OMA.P_mo_152569.levelBranch n)),
            ?_⟩
    intro N
    exact ⟨N, Nat.le_refl N, ⟨N, OMA.P_mo_152569.usesLevel_branch N⟩⟩
