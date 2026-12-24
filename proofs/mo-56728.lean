import OMAStatements.S_mo_56728

open OMA.S_mo_56728

namespace OMA.P_mo_56728

def path {A : Type} (R : A → A → Prop) : ℕ → A → Prop
  | 0, x => ¬ R x x ∧ ∀ y, ¬ R x y
  | n+1, x => ∃ y, ¬ R y y ∧ R x y ∧ path R n y

def edge {A : Type} (R : A → A → Prop) (x y : A) : Prop :=
  ∃ w, ¬ R w w ∧ R x w ∧ R w y

theorem chain {A : Type} (R : A → A → Prop) (n : ℕ)
    (s : Fin 3 → A) (i j : Fin 3) (h : i ≠ j) :
    (chainTo n i j).holds R s ↔ path R n (s i) := by
  induction n generalizing s i j with
  | zero => simp [chainTo, PureFml.holds, path, Function.update_apply, h]
  | succ n ih =>
    simp [chainTo, PureFml.holds, ih _ j i h.symm, path, Function.update_apply, h]

def bound : MixFml → ℕ
  | .atomE .. => 0
  | .atomP k _ => k+1
  | .neg φ | .exi _ φ => bound φ
  | .conj φ ψ => max (bound φ) (bound ψ)

theorem semantics {A B : Type} {R : B → B → Prop} {E : A → A → Prop}
    {P : ℕ → A → Prop} (f : A → B)
    (loop : ∀ x, R (f x) (f x)) (cover : ∀ y, R y y → ∃ x, f x = y)
    (he : ∀ x y, E x y ↔ edge R (f x) (f y))
    (hp : ∀ k, k+1 ≤ b → ∀ x, P k x ↔ path R (k+2) (f x))
    (φ : MixFml) (hb : bound φ ≤ b) (s : Fin 3 → A) :
    φ.holds E P s ↔ (relativize φ).holds R (f ∘ s) := by
  induction φ generalizing s with
  | atomE i j =>
    have spare : ∀ i j, i ≠ spareVar i j ∧ j ≠ spareVar i j := by decide
    simpa [MixFml.holds, relativize, viaWitness, PureFml.holds, Function.update_apply,
      (spare i j).1, (spare i j).2, edge] using he (s i) (s j)
  | atomP k i =>
    have nxt : ∀ i, i ≠ nextVar i := by decide
    exact (hp k hb (s i)).trans (chain R (k+2) (f ∘ s) i (nextVar i) (nxt i)).symm
  | neg φ ih => exact not_congr (ih hb s)
  | conj φ ψ ihφ ihψ =>
    exact and_congr (ihφ ((le_max_left _ _).trans hb) s)
      (ihψ ((le_max_right _ _).trans hb) s)
  | exi i φ ih =>
    simp only [MixFml.holds, relativize, PureFml.holds, Function.update_self]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨f x, loop x, by simpa only [Function.comp_update] using (ih hb _).mp hx⟩
    · rintro ⟨y, hy, hy'⟩
      obtain ⟨x, rfl⟩ := cover y hy
      exact ⟨x, (ih hb _).mpr (by simpa only [Function.comp_update] using hy')⟩

abbrev Graph (A : Type) (b : ℕ) := A ⊕ ((A × A) ⊕ Fin (b+1))

def rel {A : Type} {b : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop) :
    Graph A b → Graph A b → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr (.inl (u,v)) => x = u ∧ E u v
  | .inr (.inl (_,v)), .inl y => v = y
  | .inl x, .inr (.inr j) => 0 < j.val ∧ P (j.val-1) x
  | .inr (.inr i), .inr (.inr j) => i.val = j.val+1
  | _, _ => False

section
variable {A : Type} {b : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop)

theorem loops (x : Graph A b) : rel E P x x ↔ ∃ y : A, Sum.inl y = x := by
  rcases x with x | (⟨u,v⟩ | j) <;> simp [rel] <;> omega

theorem edges (x y : A) : edge (@rel A b E P) (.inl x) (.inl y) ↔ E x y := by
  constructor
  · rintro ⟨w, hw, h₁, h₂⟩
    rcases w with w | (⟨u,v⟩ | j)
    · exact (hw rfl).elim
    · change x = u ∧ E u v at h₁
      change v = y at h₂
      rcases h₁ with ⟨rfl, h⟩
      exact h₂ ▸ h
    · exact h₂.elim
  · intro h
    exact ⟨.inr (.inl (x,y)), id, ⟨rfl,h⟩, rfl⟩

theorem pair_path (n : ℕ) (u v : A) :
    ¬ path (@rel A b E P) n (.inr (.inl (u,v))) := by
  cases n with
  | zero => exact fun h => h.2 (.inl v) rfl
  | succ n =>
    rintro ⟨w, hw, hw', _⟩
    rcases w with w | (⟨a,c⟩ | i)
    · exact hw rfl
    · exact hw'
    · exact hw'

theorem tail_path (n : ℕ) (i : Fin (b+1)) :
    path (rel E P) n (.inr (.inr i)) ↔ n = i.val := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro h
      by_contra hn
      exact h.2 (.inr (.inr ⟨i.val-1, by omega⟩)) (by change i.val = i.val-1+1; omega)
    · intro h
      refine ⟨by simp [rel], ?_⟩
      rintro (a | (⟨u,v⟩ | j))
      · simp [rel]
      · simp [rel]
      · simp [rel]; omega
  | succ n ih =>
    constructor
    · rintro ⟨w, hw, hw', hn⟩
      rcases w with x | (⟨u,v⟩ | j)
      · exact hw'.elim
      · exact hw'.elim
      · change i.val = j.val+1 at hw'
        have := (ih j).mp hn
        omega
    · intro h
      let j : Fin (b+1) := ⟨n, by omega⟩
      exact ⟨.inr (.inr j), by simp [rel], h.symm, (ih j).mpr rfl⟩

theorem predicates (k : ℕ) (hk : k+1 ≤ b) (x : A) :
    path (@rel A b E P) (k+2) (.inl x) ↔ P k x := by
  constructor
  · rintro ⟨w, hw, hx, hn⟩
    rcases w with y | (⟨u,v⟩ | j)
    · exact (hw rfl).elim
    · exact (pair_path E P _ u v hn).elim
    · have hj := (tail_path E P (k+1) j).mp hn
      change 0 < j.val ∧ P (j.val-1) x at hx
      rw [show j.val-1 = k by omega] at hx
      exact hx.2
  · intro h
    let j : Fin (b+1) := ⟨k+1, by omega⟩
    exact ⟨.inr (.inr j), by simp [rel], ⟨by simp [j], by simpa [j] using h⟩,
      (tail_path E P _ j).mpr rfl⟩
end

theorem encode {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop)
    (φ : MixFml) (s : Fin 3 → A) (h : φ.holds E P s) :
    (toPure φ).holds (@rel A (bound φ) E P) (Sum.inl ∘ s) :=
  ⟨rfl, rfl, rfl, (semantics (R := @rel A (bound φ) E P) Sum.inl (fun _ => rfl) (fun y => (loops E P y).mp)
    (fun x y => (edges E P x y).symm) (fun k hk x => (predicates E P k hk x).symm)
    φ le_rfl s).mp h⟩

theorem decode {B : Type} (R : B → B → Prop) (φ : MixFml) (s : Fin 3 → B)
    (h : (toPure φ).holds R s) :
    ∃ t : Fin 3 → {x // R x x},
      φ.holds (fun x y => edge R x.val y.val) (fun k x => path R (k+2) x.val) t := by
  rcases h with ⟨h₀,h₁,h₂,hφ⟩
  let t : Fin 3 → {x // R x x} := fun i => ⟨s i, by fin_cases i <;> assumption⟩
  exact ⟨t, (semantics Subtype.val Subtype.property (fun y hy => ⟨⟨y,hy⟩,rfl⟩)
    (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) φ le_rfl t).mpr hφ⟩

theorem inclusion {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop)
    (ψ : PureFml) (s : Fin 3 → A) : ψ.holds E s ↔ (liftPure ψ).holds E P s := by
  induction ψ generalizing s with
  | atomR => rfl
  | neg φ ih => exact not_congr (ih s)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | exi i φ ih => exact exists_congr (fun x => ih (Function.update s i x))

theorem sat (φ : MixFml) : φ.Satisfiable ↔ (toPure φ).Satisfiable := by
  constructor
  · rintro ⟨A, _, E, P, s, h⟩
    exact ⟨Graph A (bound φ), ⟨.inl (s 0)⟩, rel E P, _, encode E P φ s h⟩
  · rintro ⟨A, _, R, s, h⟩
    obtain ⟨t, ht⟩ := decode R φ s h
    exact ⟨_, ⟨t 0⟩, _, _, t, ht⟩

end OMA.P_mo_56728

open OMA.P_mo_56728

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  classical
  refine ⟨sat, ?_, ?_, ?_⟩
  · intro φ
    constructor
    · rintro ⟨A, _, _, E, P, s, h⟩
      exact ⟨Graph A (bound φ), inferInstance, ⟨.inl (s 0)⟩, rel E P, _, encode E P φ s h⟩
    · rintro ⟨A, _, _, R, s, h⟩
      obtain ⟨t, ht⟩ := decode R φ s h
      exact ⟨_, inferInstance, ⟨t 0⟩, _, _, t, ht⟩
  · intro φ
    have hm : φ.Valid ↔ ¬ (MixFml.neg φ).Satisfiable := by
      unfold MixFml.Valid MixFml.Satisfiable
      simp only [MixFml.holds, not_exists, not_not]
    have hp : (toPureValid φ).Valid ↔ ¬ (toPure (.neg φ)).Satisfiable := by
      unfold PureFml.Valid PureFml.Satisfiable toPureValid
      simp only [PureFml.holds, not_exists]
    exact hm.trans ((not_congr (sat (.neg φ))).trans hp.symm)
  · intro ψ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨A,h,E,s,hs⟩
      exact ⟨A,h,E,fun _ _ => False,s,(inclusion E _ ψ s).mp hs⟩
    · rintro ⟨A,h,E,P,s,hs⟩
      exact ⟨A,h,E,s,(inclusion E P ψ s).mpr hs⟩
    · rintro ⟨A,f,h,E,s,hs⟩
      exact ⟨A,f,h,E,fun _ _ => False,s,(inclusion E _ ψ s).mp hs⟩
    · rintro ⟨A,f,h,E,P,s,hs⟩
      exact ⟨A,f,h,E,s,(inclusion E P ψ s).mpr hs⟩
    · intro h A _ E P s
      exact (inclusion E P ψ s).mp (h A E s)
    · intro h A _ E s
      exact (inclusion E (fun _ _ => False) ψ s).mpr (h A E _ s)
