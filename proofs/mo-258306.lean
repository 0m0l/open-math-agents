import OMAStatements.S_mo_258306
import Mathlib

open OMA.S_mo_258306

namespace OMA.P_mo_258306


theorem fin_succ_all {n m : Nat} (hm : m < n) {P : Fin n → Prop} {Q : Prop}
    (h0 : Q ↔ ∀ i : Fin n, i.val < m → P i) :
    (P ⟨m, hm⟩ ∧ Q) ↔ ∀ i : Fin n, i.val < m + 1 → P i := by
  rw [h0]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h2 i h
    · have : i = ⟨m, hm⟩ := Fin.ext h
      subst this; exact h1
  · intro h
    exact ⟨h _ (Nat.lt_succ_self m), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem fin_succ_ex {n m : Nat} (hm : m < n) {P : Fin n → Prop} {Q : Prop}
    (h0 : Q ↔ ∃ i : Fin n, i.val < m ∧ P i) :
    (P ⟨m, hm⟩ ∨ Q) ↔ ∃ i : Fin n, i.val < m + 1 ∧ P i := by
  rw [h0]
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨_, Nat.lt_succ_self m, h⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
    · exact Or.inr ⟨i, h', h⟩
    · have : i = ⟨m, hm⟩ := Fin.ext h'
      subst this; exact Or.inl h

theorem extEnv_eta {A : Type} {n : Nat} (env : Fin (n + 1) → A) :
    extEnv (fun i : Fin n => env i.succ) (env ⟨0, Nat.zero_lt_succ n⟩) = env := by
  funext i
  rcases i with ⟨_ | i, hi⟩ <;> rfl

theorem extEnv_comp {A B : Type} {n : Nat} (g : A → B) (env : Fin n → A) (a : A) :
    extEnv (fun i => g (env i)) (g a) = fun i => g (extEnv env a i) := by
  funext i
  rcases i with ⟨_ | i, hi⟩ <;> rfl

theorem elim0_eq {A : Type} (env : Fin 0 → A) : env = Fin.elim0 := funext (fun i => i.elim0)

theorem wrapAll_sat {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    ∀ (k : Nat) (φ : Formula sig k), Sat M Fin.elim0 (wrapAll φ) ↔ ∀ env : Fin k → A, Sat M env φ
  | 0, φ => by
    show Sat M Fin.elim0 φ ↔ _
    constructor
    · intro h env; rw [elim0_eq env]; exact h
    · intro h; exact h _
  | k + 1, φ => by
    show Sat M Fin.elim0 (wrapAll (Formula.all φ)) ↔ _
    rw [wrapAll_sat M k (Formula.all φ)]
    constructor
    · intro h env
      have := h (fun i => env i.succ) (env ⟨0, Nat.zero_lt_succ k⟩)
      rwa [extEnv_eta] at this
    · intro h env a; exact h _

theorem wrapEx_sat {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    ∀ (k : Nat) (φ : Formula sig k), Sat M Fin.elim0 (wrapEx φ) ↔ ∃ env : Fin k → A, Sat M env φ
  | 0, φ => by
    show Sat M Fin.elim0 φ ↔ _
    constructor
    · intro h; exact ⟨_, h⟩
    · rintro ⟨env, h⟩; rw [elim0_eq env] at h; exact h
  | k + 1, φ => by
    show Sat M Fin.elim0 (wrapEx (Formula.ex φ)) ↔ _
    rw [wrapEx_sat M k (Formula.ex φ)]
    constructor
    · rintro ⟨env, a, h⟩; exact ⟨_, h⟩
    · rintro ⟨env, h⟩
      refine ⟨fun i => env i.succ, env ⟨0, Nat.zero_lt_succ k⟩, ?_⟩
      rw [extEnv_eta]; exact h

theorem distinctFrom_sat {sig : RelSig} {A : Type} (M : RelStruct sig A) {n : Nat} (i : Fin n)
    (env : Fin n → A) :
    ∀ (m : Nat) (hm : m ≤ n), Sat M env (distinctFrom sig i m hm) ↔
      ∀ j : Fin n, j.val < m → env i ≠ env j
  | 0, _ => by simp [distinctFrom, Sat]
  | m + 1, hm => fin_succ_all hm (distinctFrom_sat M i env m _)

theorem distinctAll_sat {sig : RelSig} {A : Type} (M : RelStruct sig A) {n : Nat}
    (env : Fin n → A) :
    ∀ (m : Nat) (hm : m ≤ n), Sat M env (distinctAll sig m hm) ↔
      ∀ i : Fin n, i.val < m → ∀ j : Fin n, j.val < i.val → env i ≠ env j
  | 0, _ => by simp [distinctAll, Sat]
  | m + 1, hm =>
    (and_congr (distinctFrom_sat M _ env m _) Iff.rfl).trans
      (fin_succ_all hm (distinctAll_sat M env m _))

theorem infAxiom_sat {sig : RelSig} {A : Type} (M : RelStruct sig A) (n : Nat) :
    Models M (infAxiom sig n) ↔ ∃ env : Fin n → A, Function.Injective env := by
  unfold Models infAxiom
  rw [wrapEx_sat]
  constructor
  · rintro ⟨env, h⟩
    rw [distinctAll_sat] at h
    refine ⟨env, fun x y hxy => ?_⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · exact h y y.isLt x hl hxy.symm
    · exact h x x.isLt y hl hxy
  · rintro ⟨env, h⟩
    refine ⟨env, (distinctAll_sat M env n _).2 ?_⟩
    intro i _ j hj heq
    have := h heq
    subst this
    exact Nat.lt_irrefl _ hj

theorem fresh_of_inf {sig : RelSig} {A : Type} (M : RelStruct sig A)
    (h : ∀ n, Models M (infAxiom sig n)) :
    ∀ {n : Nat} (env : Fin n → A), ∃ a, ∀ i, env i ≠ a := by
  intro n env
  obtain ⟨g, hg⟩ := (infAxiom_sat M (n + 1)).1 (h (n + 1))
  by_contra hc
  push_neg at hc
  choose f hf using hc
  have hinj : Function.Injective (fun x => f (g x)) := by
    intro x y hxy
    apply hg
    rw [← hf (g x), ← hf (g y)]
    simp only at hxy
    rw [hxy]
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem infAxiom_of_inj {sig : RelSig} {A : Type} (M : RelStruct sig A) (g : Nat → A)
    (hg : Function.Injective g) (n : Nat) : Models M (infAxiom sig n) :=
  (infAxiom_sat M n).2 ⟨fun i => g i.val, fun _ _ h => Fin.ext (hg h)⟩

theorem natInf (n : Nat) : Models (pureStruct Nat) (infAxiom [] n) :=
  infAxiom_of_inj _ id (fun _ _ h => h) n


def IsQF {sig : RelSig} : {n : Nat} → Formula sig n → Prop
  | _, Formula.eq _ _ => True
  | _, Formula.rel _ _ => True
  | _, Formula.bot => True
  | _, Formula.neg φ => IsQF φ
  | _, Formula.and φ ψ => IsQF φ ∧ IsQF ψ
  | _, Formula.or φ ψ => IsQF φ ∧ IsQF ψ
  | _, Formula.imp φ ψ => IsQF φ ∧ IsQF ψ
  | _, Formula.all _ => False
  | _, Formula.ex _ => False

theorem substZero_qf {n : Nat} (t : Fin n) : (ψ : Formula [] (n + 1)) → IsQF (substZero t ψ)
  | .eq _ _ => by simp [substZero, IsQF]
  | .rel r _ => r.elim0
  | .bot => by simp [substZero, IsQF]
  | .neg φ => by simp only [substZero, IsQF]; exact substZero_qf t φ
  | .and φ ψ => by simp only [substZero, IsQF]; exact ⟨substZero_qf t φ, substZero_qf t ψ⟩
  | .or φ ψ => by simp only [substZero, IsQF]; exact ⟨substZero_qf t φ, substZero_qf t ψ⟩
  | .imp φ ψ => by simp only [substZero, IsQF]; exact ⟨substZero_qf t φ, substZero_qf t ψ⟩
  | .all _ => by simp [substZero, IsQF]
  | .ex _ => by simp [substZero, IsQF]

theorem substFresh_qf {n : Nat} : (ψ : Formula [] (n + 1)) → IsQF (substFresh ψ)
  | .eq i j => by
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;> simp only [substFresh] <;>
      simp [IsQF]
  | .rel r _ => r.elim0
  | .bot => by simp [substFresh, IsQF]
  | .neg φ => by simp only [substFresh, IsQF]; exact substFresh_qf φ
  | .and φ ψ => by simp only [substFresh, IsQF]; exact ⟨substFresh_qf φ, substFresh_qf ψ⟩
  | .or φ ψ => by simp only [substFresh, IsQF]; exact ⟨substFresh_qf φ, substFresh_qf ψ⟩
  | .imp φ ψ => by simp only [substFresh, IsQF]; exact ⟨substFresh_qf φ, substFresh_qf ψ⟩
  | .all _ => by simp [substFresh, IsQF]
  | .ex _ => by simp [substFresh, IsQF]

theorem orSubsts_qf {n : Nat} (ψ : Formula [] (n + 1)) :
    ∀ (m : Nat) (hm : m ≤ n), IsQF (orSubsts ψ m hm)
  | 0, _ => trivial
  | m + 1, _ => ⟨substZero_qf _ ψ, orSubsts_qf ψ m _⟩

theorem andSubsts_qf {n : Nat} (ψ : Formula [] (n + 1)) :
    ∀ (m : Nat) (hm : m ≤ n), IsQF (andSubsts ψ m hm)
  | 0, _ => trivial
  | m + 1, _ => ⟨substZero_qf _ ψ, andSubsts_qf ψ m _⟩

theorem qePure_qf : ∀ {n : Nat} (φ : Formula [] n), IsQF (qePure φ)
  | _, .eq _ _ => trivial
  | _, .rel r _ => r.elim0
  | _, .bot => trivial
  | _, .neg φ => qePure_qf φ
  | _, .and φ ψ => ⟨qePure_qf φ, qePure_qf ψ⟩
  | _, .or φ ψ => ⟨qePure_qf φ, qePure_qf ψ⟩
  | _, .imp φ ψ => ⟨qePure_qf φ, qePure_qf ψ⟩
  | _, .all φ => ⟨substFresh_qf _, andSubsts_qf _ _ _⟩
  | _, .ex φ => ⟨substFresh_qf _, orSubsts_qf _ _ _⟩

theorem substZero_sat {A : Type} {n : Nat} (t : Fin n) (env : Fin n → A) :
    (ψ : Formula [] (n + 1)) → IsQF ψ →
      (Sat (pureStruct A) env (substZero t ψ) ↔ Sat (pureStruct A) (extEnv env (env t)) ψ)
  | .eq i j, _ => by
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;> simp only [substZero] <;> exact Iff.rfl
  | .rel r _, _ => r.elim0
  | .bot, _ => by simp only [substZero]; exact Iff.rfl
  | .neg φ, h => by simp only [substZero]; exact not_congr (substZero_sat t env φ h)
  | .and φ ψ, h => by
    simp only [substZero]; exact and_congr (substZero_sat t env φ h.1) (substZero_sat t env ψ h.2)
  | .or φ ψ, h => by
    simp only [substZero]; exact or_congr (substZero_sat t env φ h.1) (substZero_sat t env ψ h.2)
  | .imp φ ψ, h => by
    simp only [substZero]; exact imp_congr (substZero_sat t env φ h.1) (substZero_sat t env ψ h.2)
  | .all _, h => h.elim
  | .ex _, h => h.elim

theorem substFresh_sat {A : Type} {n : Nat} (env : Fin n → A) (a : A) (ha : ∀ i, env i ≠ a) :
    (ψ : Formula [] (n + 1)) → IsQF ψ →
      (Sat (pureStruct A) env (substFresh ψ) ↔ Sat (pureStruct A) (extEnv env a) ψ)
  | .eq ⟨0, _⟩ ⟨0, _⟩, _ => by simp only [substFresh]; exact ⟨fun _ => rfl, fun _ h => h⟩
  | .eq ⟨0, _⟩ ⟨j + 1, _⟩, _ => by
    simp only [substFresh]; exact ⟨False.elim, fun h => ha _ h.symm⟩
  | .eq ⟨i + 1, _⟩ ⟨0, _⟩, _ => by simp only [substFresh]; exact ⟨False.elim, fun h => ha _ h⟩
  | .eq ⟨i + 1, _⟩ ⟨j + 1, _⟩, _ => by simp only [substFresh]; exact Iff.rfl
  | .rel r _, _ => r.elim0
  | .bot, _ => by simp only [substFresh]; exact Iff.rfl
  | .neg φ, h => by simp only [substFresh]; exact not_congr (substFresh_sat env a ha φ h)
  | .and φ ψ, h => by
    simp only [substFresh]
    exact and_congr (substFresh_sat env a ha φ h.1) (substFresh_sat env a ha ψ h.2)
  | .or φ ψ, h => by
    simp only [substFresh]
    exact or_congr (substFresh_sat env a ha φ h.1) (substFresh_sat env a ha ψ h.2)
  | .imp φ ψ, h => by
    simp only [substFresh]
    exact imp_congr (substFresh_sat env a ha φ h.1) (substFresh_sat env a ha ψ h.2)
  | .all _, h => h.elim
  | .ex _, h => h.elim

theorem orSubsts_sat {A : Type} {n : Nat} (env : Fin n → A) (ψ : Formula [] (n + 1))
    (hψ : IsQF ψ) : ∀ (m : Nat) (hm : m ≤ n),
      Sat (pureStruct A) env (orSubsts ψ m hm) ↔
        ∃ t : Fin n, t.val < m ∧ Sat (pureStruct A) (extEnv env (env t)) ψ
  | 0, _ => by simp [orSubsts, Sat]
  | m + 1, hm =>
    (or_congr (substZero_sat _ env ψ hψ) Iff.rfl).trans
      (fin_succ_ex hm (orSubsts_sat env ψ hψ m _))

theorem andSubsts_sat {A : Type} {n : Nat} (env : Fin n → A) (ψ : Formula [] (n + 1))
    (hψ : IsQF ψ) : ∀ (m : Nat) (hm : m ≤ n),
      Sat (pureStruct A) env (andSubsts ψ m hm) ↔
        ∀ t : Fin n, t.val < m → Sat (pureStruct A) (extEnv env (env t)) ψ
  | 0, _ => by simp [andSubsts, Sat]
  | m + 1, hm =>
    (and_congr (substZero_sat _ env ψ hψ) Iff.rfl).trans
      (fin_succ_all hm (andSubsts_sat env ψ hψ m _))

theorem qe_sat {A : Type} (hf : ∀ {n : Nat} (env : Fin n → A), ∃ a, ∀ i, env i ≠ a) :
    ∀ {n : Nat} (φ : Formula [] n) (env : Fin n → A),
      Sat (pureStruct A) env (qePure φ) ↔ Sat (pureStruct A) env φ
  | _, .eq _ _, _ => Iff.rfl
  | _, .rel r _, _ => r.elim0
  | _, .bot, _ => Iff.rfl
  | _, .neg φ, env => not_congr (qe_sat hf φ env)
  | _, .and φ ψ, env => and_congr (qe_sat hf φ env) (qe_sat hf ψ env)
  | _, .or φ ψ, env => or_congr (qe_sat hf φ env) (qe_sat hf ψ env)
  | _, .imp φ ψ, env => imp_congr (qe_sat hf φ env) (qe_sat hf ψ env)
  | n, .all φ, env => by
    have hq : IsQF (qePure φ) := qePure_qf φ
    change Sat _ env (substFresh (qePure φ)) ∧ Sat _ env (andSubsts (qePure φ) n (Nat.le_refl n))
      ↔ ∀ a, Sat _ (extEnv env a) φ
    rw [andSubsts_sat env _ hq]
    constructor
    · rintro ⟨h1, h2⟩ a
      rw [← qe_sat hf φ]
      by_cases hx : ∃ t, env t = a
      · obtain ⟨t, rfl⟩ := hx; exact h2 t t.isLt
      · push_neg at hx; exact (substFresh_sat env a hx _ hq).1 h1
    · intro h
      obtain ⟨a0, ha0⟩ := hf env
      exact ⟨(substFresh_sat env a0 ha0 _ hq).2 ((qe_sat hf φ _).2 (h a0)),
        fun t _ => (qe_sat hf φ _).2 (h _)⟩
  | n, .ex φ, env => by
    have hq : IsQF (qePure φ) := qePure_qf φ
    change Sat _ env (substFresh (qePure φ)) ∨ Sat _ env (orSubsts (qePure φ) n (Nat.le_refl n))
      ↔ ∃ a, Sat _ (extEnv env a) φ
    rw [orSubsts_sat env _ hq]
    constructor
    · rintro (h1 | ⟨t, _, h2⟩)
      · obtain ⟨a0, ha0⟩ := hf env
        exact ⟨a0, (qe_sat hf φ _).1 ((substFresh_sat env a0 ha0 _ hq).1 h1)⟩
      · exact ⟨_, (qe_sat hf φ _).1 h2⟩
    · rintro ⟨a, ha⟩
      rw [← qe_sat hf φ] at ha
      by_cases hx : ∃ t, env t = a
      · obtain ⟨t, rfl⟩ := hx; exact Or.inr ⟨t, t.isLt, ha⟩
      · push_neg at hx; exact Or.inl ((substFresh_sat env a hx _ hq).2 ha)

theorem evalClosed_sat {A : Type} : (ψ : Formula [] 0) → IsQF ψ →
    (evalClosedQF ψ = true ↔ Sat (pureStruct A) Fin.elim0 ψ)
  | .eq i _, _ => i.elim0
  | .rel r _, _ => r.elim0
  | .bot, _ => by simp [evalClosedQF, Sat]
  | .neg φ, h => by
    have ih := @evalClosed_sat A φ h
    simp only [evalClosedQF]; show (!evalClosedQF φ) = true ↔ ¬ Sat _ Fin.elim0 φ
    rw [← ih]; cases evalClosedQF φ <;> simp
  | .and φ ψ, h => by
    simp only [evalClosedQF]; show (evalClosedQF φ && evalClosedQF ψ) = true ↔ _ ∧ _
    rw [Bool.and_eq_true, evalClosed_sat φ h.1, evalClosed_sat ψ h.2]
  | .or φ ψ, h => by
    simp only [evalClosedQF]; show (evalClosedQF φ || evalClosedQF ψ) = true ↔ _ ∨ _
    rw [Bool.or_eq_true, evalClosed_sat φ h.1, evalClosed_sat ψ h.2]
  | .imp φ ψ, h => by
    simp only [evalClosedQF]; show (!evalClosedQF φ || evalClosedQF ψ) = true ↔ (_ → _)
    rw [← evalClosed_sat φ h.1, ← evalClosed_sat ψ h.2]
    cases evalClosedQF φ <;> cases evalClosedQF ψ <;> simp
  | .all _, h => h.elim
  | .ex _, h => h.elim

theorem part2 : ∀ (A : Type), (∀ n : Nat, Models (pureStruct A) (infAxiom [] n)) →
    ∀ φ : Sentence [], decidePureSet φ = true ↔ Models (pureStruct A) φ := by
  intro A hA φ
  have hf : ∀ {n : Nat} (env : Fin n → A), ∃ a, ∀ i, env i ≠ a :=
    fun env => fresh_of_inf (pureStruct A) hA env
  unfold decidePureSet Models
  rw [evalClosed_sat (A := A) _ (qePure_qf φ), qe_sat hf]

theorem qf_pat {A B : Type} : ∀ {n : Nat} (ψ : Formula [] n), IsQF ψ →
    ∀ (e1 : Fin n → A) (e2 : Fin n → B), (∀ i j, e1 i = e1 j ↔ e2 i = e2 j) →
    (Sat (pureStruct A) e1 ψ ↔ Sat (pureStruct B) e2 ψ)
  | _, .eq i j, _, _, _, h => h i j
  | _, .rel r _, _, _, _, _ => r.elim0
  | _, .bot, _, _, _, _ => Iff.rfl
  | _, .neg φ, hq, e1, e2, h => not_congr (qf_pat φ hq e1 e2 h)
  | _, .and φ ψ, hq, e1, e2, h => and_congr (qf_pat φ hq.1 e1 e2 h) (qf_pat ψ hq.2 e1 e2 h)
  | _, .or φ ψ, hq, e1, e2, h => or_congr (qf_pat φ hq.1 e1 e2 h) (qf_pat ψ hq.2 e1 e2 h)
  | _, .imp φ ψ, hq, e1, e2, h => imp_congr (qf_pat φ hq.1 e1 e2 h) (qf_pat ψ hq.2 e1 e2 h)
  | _, .all _, hq, _, _, _ => hq.elim
  | _, .ex _, hq, _, _, _ => hq.elim

theorem freshNat : ∀ {n : Nat} (env : Fin n → Nat), ∃ a, ∀ i, env i ≠ a :=
  fresh_of_inf (pureStruct Nat) natInf

theorem patN {n : Nat} (φ : Formula [] n) (e1 e2 : Fin n → Nat)
    (h : ∀ i j, e1 i = e1 j ↔ e2 i = e2 j) :
    Sat (pureStruct Nat) e1 φ ↔ Sat (pureStruct Nat) e2 φ := by
  rw [← qe_sat freshNat φ e1, ← qe_sat freshNat φ e2]
  exact qf_pat _ (qePure_qf φ) e1 e2 h


theorem embedPure_sat {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    ∀ {n : Nat} (ψ : Formula [] n) (env : Fin n → A),
      Sat M env (embedPure sig ψ) ↔ Sat (pureStruct A) env ψ
  | _, .eq _ _, _ => Iff.rfl
  | _, .rel r _, _ => r.elim0
  | _, .bot, _ => Iff.rfl
  | _, .neg φ, env => not_congr (embedPure_sat M φ env)
  | _, .and φ ψ, env => and_congr (embedPure_sat M φ env) (embedPure_sat M ψ env)
  | _, .or φ ψ, env => or_congr (embedPure_sat M φ env) (embedPure_sat M ψ env)
  | _, .imp φ ψ, env => imp_congr (embedPure_sat M φ env) (embedPure_sat M ψ env)
  | _, .all φ, env => forall_congr' fun a => embedPure_sat M φ (extEnv env a)
  | _, .ex φ, env => exists_congr fun a => embedPure_sat M φ (extEnv env a)

theorem qfAux_sat {sig : RelSig} (I : PureInterp1D sig) {A : Type} (M : RelStruct sig A) :
    ∀ (m : Nat) (hm : m ≤ sig.length), Sat M Fin.elim0 (qfAxiom1DAux I m hm) ↔
      ∀ r : Fin sig.length, r.val < m →
        ∀ v : Fin (sig.get r) → A, (M.interp r v ↔ Sat (pureStruct A) v (qePure (I.rels r)))
  | 0, _ => by simp [qfAxiom1DAux, Sat]
  | m + 1, hm => by
    refine (and_congr ?_ Iff.rfl).trans (fin_succ_all hm (qfAux_sat I M m _))
    rw [wrapAll_sat]
    apply forall_congr'
    intro v
    show ((M.interp _ v → Sat M v _) ∧ (Sat M v _ → M.interp _ v)) ↔ _
    rw [embedPure_sat]
    exact iff_def.symm

theorem part4 {sig : RelSig} (I : PureInterp1D sig) :
    IsTotallyCategoricalQF (qfAxiom1D I) ∧ SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I) := by
  have hsat : SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I) := by
    refine ⟨?_, infAxiom_of_inj _ id (fun _ _ h => h)⟩
    unfold qfAxiom1D Models
    rw [qfAux_sat]
    intro r _ v
    exact (qe_sat freshNat _ v).symm
  refine ⟨⟨⟨Nat, _, hsat⟩, ?_⟩, hsat⟩
  intro A B M N hM hN ⟨e⟩
  have hM' := (qfAux_sat I M _ _).1 hM.1
  have hN' := (qfAux_sat I N _ _).1 hN.1
  refine ⟨{ toBijection := e, map_rel := ?_ }⟩
  intro r v
  rw [hM' r r.isLt v, hN' r r.isLt _]
  refine qf_pat _ (qePure_qf _) v (fun k => e.toFun (v k)) (fun i j => ⟨fun h => by rw [h], ?_⟩)
  intro h
  have := congrArg e.invFun h
  rwa [e.left_inv, e.left_inv] at this


theorem relU_sat {sig : RelSig} {A B : Type} (M : RelStruct (1 :: sig) A) (N : RelStruct sig B)
    (e : B → A) (he : Function.Injective e)
    (hU : ∀ a, M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => a) ↔ ∃ b, e b = a)
    (hR : ∀ (r : Fin sig.length) (w : Fin (sig.get r) → B),
      M.interp r.succ (fun k => e (w k)) ↔ N.interp r w) :
    ∀ {n : Nat} (φ : Formula sig n) (env : Fin n → B),
      Sat M (fun i => e (env i)) (relativizeU φ) ↔ Sat N env φ
  | _, .eq _ _, _ => he.eq_iff
  | _, .rel r args, env => hR r (fun k => env (args k))
  | _, .bot, _ => Iff.rfl
  | _, .neg φ, env => not_congr (relU_sat M N e he hU hR φ env)
  | _, .and φ ψ, env => and_congr (relU_sat M N e he hU hR φ env) (relU_sat M N e he hU hR ψ env)
  | _, .or φ ψ, env => or_congr (relU_sat M N e he hU hR φ env) (relU_sat M N e he hU hR ψ env)
  | _, .imp φ ψ, env => imp_congr (relU_sat M N e he hU hR φ env) (relU_sat M N e he hU hR ψ env)
  | _, .all φ, env => by
    constructor
    · intro h b
      have h1 := h (e b) ((hU (e b)).2 ⟨b, rfl⟩)
      rw [extEnv_comp] at h1
      exact (relU_sat M N e he hU hR φ (extEnv env b)).1 h1
    · intro h a ha
      obtain ⟨b, rfl⟩ := (hU a).1 ha
      rw [extEnv_comp]
      exact (relU_sat M N e he hU hR φ (extEnv env b)).2 (h b)
  | _, .ex φ, env => by
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, rfl⟩ := (hU a).1 ha
      rw [extEnv_comp] at h
      exact ⟨b, (relU_sat M N e he hU hR φ _).1 h⟩
    · rintro ⟨b, h⟩
      refine ⟨e b, (hU (e b)).2 ⟨b, rfl⟩, ?_⟩
      rw [extEnv_comp]
      exact (relU_sat M N e he hU hR φ _).2 h

theorem conjOverRels_sat {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A)
    (f : Fin sig.length → Sentence (1 :: sig)) :
    ∀ (m : Nat) (hm : m ≤ sig.length), Sat M Fin.elim0 (conjOverRels f m hm) ↔
      ∀ r : Fin sig.length, r.val < m → Sat M Fin.elim0 (f r)
  | 0, _ => by simp [conjOverRels, Sat]
  | m + 1, hm => fin_succ_all hm (conjOverRels_sat M f m _)

theorem uAllConj_sat {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A) {n : Nat}
    (env : Fin n → A) : ∀ (m : Nat) (hm : m ≤ n), Sat M env (uAllConj sig m hm) ↔
      ∀ i : Fin n, i.val < m → M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => env i)
  | 0, _ => by simp [uAllConj, Sat]
  | m + 1, hm => fin_succ_all hm (uAllConj_sat M env m _)

theorem all_empty {sig : RelSig} (φ : Sentence sig)
    (hun : ∀ (A : Type), Nonempty A → ∀ (M : RelStruct sig A), ¬ Models M φ)
    {A : Type} (M : RelStruct (1 :: sig) A) (hM : SatisfiesQF M (tcReduction sig φ)) :
    ∀ r v, ¬ M.interp r v := by
  rcases hM.1 with ⟨hE1, hE2⟩ | ⟨⟨a, ha⟩, -, hφ⟩
  · rw [conjOverRels_sat] at hE2
    intro r v
    rcases r with ⟨_ | r, hr⟩
    · have hv : v = fun _ => v ⟨0, Nat.zero_lt_one⟩ := by
        funext k
        congr 1
        apply Fin.ext
        have : k.val < 1 := k.isLt
        show k.val = 0
        omega
      intro h
      rw [hv] at h
      exact hE1 _ h
    · have := hE2 ⟨r, Nat.lt_of_succ_lt_succ hr⟩ (Nat.lt_of_succ_lt_succ hr)
      unfold emptyRel at this
      rw [wrapAll_sat] at this
      exact this v
  · exfalso
    let U : A → Prop := fun x => M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => x)
    let N : RelStruct sig {x // U x} := ⟨fun r w => M.interp r.succ (fun k => (w k).val)⟩
    have key := relU_sat M N Subtype.val Subtype.val_injective
      (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩)
      (fun _ _ => Iff.rfl) φ Fin.elim0
    have e0 : (fun i : Fin 0 => ((Fin.elim0 i : {x // U x})).val) = Fin.elim0 := elim0_eq _
    rw [e0] at key
    exact hun _ ⟨⟨a, ha⟩⟩ N (key.1 hφ)

def extInterp {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    (r : Fin (1 :: sig).length) → (Fin ((1 :: sig).get r) → A ⊕ Nat) → Prop
  | ⟨0, _⟩, v => ∀ k, (v k).isLeft = true
  | ⟨r + 1, h⟩, v => ∃ w : Fin (sig.get ⟨r, Nat.lt_of_succ_lt_succ h⟩) → A,
      (∀ k, v k = Sum.inl (w k)) ∧ M.interp ⟨r, Nat.lt_of_succ_lt_succ h⟩ w

def emptyStruct (sig : RelSig) (C : Type) : RelStruct (1 :: sig) C := ⟨fun _ _ => False⟩

theorem empty_sat {sig : RelSig} (φ : Sentence sig) (C : Type) (g : Nat → C)
    (hg : Function.Injective g) : SatisfiesQF (emptyStruct sig C) (tcReduction sig φ) := by
  refine ⟨Or.inl ⟨fun _ h => h, ?_⟩, infAxiom_of_inj _ g hg⟩
  rw [conjOverRels_sat]
  intro r _
  unfold emptyRel
  rw [wrapAll_sat]
  intro env h
  exact h

theorem part1 (sig : RelSig) (φ : Sentence sig) :
    (∀ (A : Type), Nonempty A → ∀ (M : RelStruct sig A), ¬ Models M φ) ↔
      IsTotallyCategoricalQF (tcReduction sig φ) := by
  constructor
  · intro hun
    refine ⟨⟨Nat, _, empty_sat φ Nat id (fun _ _ h => h)⟩, ?_⟩
    intro A B M N hM hN ⟨e⟩
    exact ⟨StructIso.mk e
      (fun r v => iff_of_false (all_empty φ hun M hM r v) (all_empty φ hun N hN r _))⟩
  · intro hTC A hA M hM
    obtain ⟨a⟩ := hA
    let M1 : RelStruct (1 :: sig) (A ⊕ Nat) := ⟨extInterp M⟩
    have hU : ∀ x, M1.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => x) ↔
        ∃ b, Sum.inl b = x := by
      intro x
      constructor
      · intro h
        have := h ⟨0, Nat.zero_lt_one⟩
        cases x with
        | inl b => exact ⟨b, rfl⟩
        | inr _ => simp at this
      · rintro ⟨b, rfl⟩ _; rfl
    have hR : ∀ (r : Fin sig.length) (w : Fin (sig.get r) → A),
        M1.interp r.succ (fun k => Sum.inl (w k)) ↔ M.interp r w := by
      intro r w
      rcases r with ⟨r, hr⟩
      constructor
      · rintro ⟨w', hw, h⟩
        have : w = w' := funext fun k => Sum.inl_injective (hw k)
        subst this; exact h
      · intro h; exact ⟨w, fun _ => rfl, h⟩
    have hM1 : SatisfiesQF M1 (tcReduction sig φ) := by
      refine ⟨Or.inr ⟨⟨Sum.inl a, fun _ => rfl⟩, ?_, ?_⟩, infAxiom_of_inj _ Sum.inr Sum.inr_injective⟩
      · unfold onUOnly
        rw [conjOverRels_sat]
        intro r _
        rw [wrapAll_sat]
        intro env henv
        rw [uAllConj_sat]
        intro i _
        rcases r with ⟨r, hr⟩
        obtain ⟨w, hw, _⟩ := henv
        intro _
        show (env i).isLeft = true
        rw [show env i = Sum.inl (w i) from hw i]; rfl
      · have key := relU_sat M1 M Sum.inl Sum.inl_injective hU hR φ Fin.elim0
        rw [elim0_eq (fun i : Fin 0 => (Sum.inl (Fin.elim0 i) : A ⊕ Nat))] at key
        exact key.2 hM
    obtain ⟨f⟩ := hTC.2 _ _ M1 (emptyStruct sig (A ⊕ Nat)) hM1
      (empty_sat φ _ Sum.inr Sum.inr_injective) ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
    exact (f.map_rel ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => Sum.inl a)).1 (fun _ => rfl)


def uncur {m k : Nat} (us : Fin m → Fin k → Nat) (j : Fin (m * k)) : Nat :=
  us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
    ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by
      subst hk; exact Nat.not_lt_zero _ j.isLt))⟩

def epair {k : Nat} (u v : Fin k → Nat) : Fin (k + k) → Nat := fun j =>
  if h : j.val < k then u ⟨j.val, h⟩
  else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩

theorem blockIdx_div {m k : Nat} (b : Fin m) (i : Fin k) : (blockIdx b i).val / k = b.val := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  show (b.val * k + i.val) / k = b.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt, Nat.zero_add]

theorem blockIdx_mod {m k : Nat} (b : Fin m) (i : Fin k) : (blockIdx b i).val % k = i.val := by
  show (b.val * k + i.val) % k = i.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

theorem uncur_blockIdx {m k : Nat} (us : Fin m → Fin k → Nat) (b : Fin m) (i : Fin k) :
    uncur us (blockIdx b i) = us b i := by
  unfold uncur
  congr 1
  · exact Fin.ext (blockIdx_div b i)
  · exact Fin.ext (blockIdx_mod b i)

theorem uncur_surj {m k : Nat} (env : Fin (m * k) → Nat) :
    uncur (fun b i => env (blockIdx b i)) = env := by
  funext j
  show env (blockIdx _ _) = env j
  congr 1
  exact Fin.ext (Nat.div_add_mod' j.val k)

theorem uncur_pair {m k : Nat} (us : Fin m → Fin k → Nat) (b1 b2 : Fin m) (j : Fin (k + k)) :
    uncur us (pairBlockIdx b1 b2 j) = epair (us b1) (us b2) j := by
  unfold pairBlockIdx epair
  by_cases h : j.val < k
  · rw [dif_pos h, dif_pos h, uncur_blockIdx]
  · rw [dif_neg h, dif_neg h, uncur_blockIdx]

theorem mapVars_sat {A : Type} : ∀ {m n : Nat} (f : Fin m → Fin n) (φ : Formula [] m)
    (env : Fin n → A), Sat (pureStruct A) env (mapVarsPure f φ) ↔
      Sat (pureStruct A) (fun j => env (f j)) φ
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .rel r _, _ => r.elim0
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, f, .neg φ, env => not_congr (mapVars_sat f φ env)
  | _, _, f, .and φ ψ, env => and_congr (mapVars_sat f φ env) (mapVars_sat f ψ env)
  | _, _, f, .or φ ψ, env => or_congr (mapVars_sat f φ env) (mapVars_sat f ψ env)
  | _, _, f, .imp φ ψ, env => imp_congr (mapVars_sat f φ env) (mapVars_sat f ψ env)
  | _, _, f, .all φ, env => forall_congr' fun a => by
      refine (mapVars_sat _ φ (extEnv env a)).trans ?_
      apply iff_of_eq; congr 1; funext j; rcases j with ⟨_ | j, hj⟩ <;> rfl
  | _, _, f, .ex φ, env => exists_congr fun a => by
      refine (mapVars_sat _ φ (extEnv env a)).trans ?_
      apply iff_of_eq; congr 1; funext j; rcases j with ⟨_ | j, hj⟩ <;> rfl

theorem mapVars_sat' {A : Type} {m n : Nat} (f : Fin m → Fin n) (φ : Formula [] m)
    (env : Fin n → A) (env' : Fin m → A) (h : ∀ j, env (f j) = env' j) :
    Sat (pureStruct A) env (mapVarsPure f φ) ↔ Sat (pureStruct A) env' φ := by
  rw [mapVars_sat]
  rw [show (fun j => env (f j)) = env' from funext h]

@[simp] theorem hd_simp {m k : Nat} (us : Fin m → Fin k → Nat) (b : Fin m) (φ : Formula [] k) :
    Sat (pureStruct Nat) (uncur us) (mapVarsPure (blockIdx b) φ) ↔ Sat (pureStruct Nat) (us b) φ :=
  mapVars_sat' _ _ _ _ (fun j => uncur_blockIdx us b j)

@[simp] theorem he_simp {m k : Nat} (us : Fin m → Fin k → Nat) (b1 b2 : Fin m)
    (φ : Formula [] (k + k)) :
    Sat (pureStruct Nat) (uncur us) (mapVarsPure (pairBlockIdx b1 b2) φ) ↔
      Sat (pureStruct Nat) (epair (us b1) (us b2)) φ :=
  mapVars_sat' _ _ _ _ (fun j => uncur_pair us b1 b2 j)

theorem wrapAll_blocks {m k : Nat} (ψ : Formula [] (m * k)) :
    Sat (pureStruct Nat) Fin.elim0 (wrapAll ψ) ↔
      ∀ us : Fin m → Fin k → Nat, Sat (pureStruct Nat) (uncur us) ψ := by
  rw [wrapAll_sat]
  constructor
  · intro h us; exact h _
  · intro h env; rw [← uncur_surj env]; exact h _

theorem wrapEx_blocks {m k : Nat} (ψ : Formula [] (m * k)) :
    Sat (pureStruct Nat) Fin.elim0 (wrapEx ψ) ↔
      ∃ us : Fin m → Fin k → Nat, Sat (pureStruct Nat) (uncur us) ψ := by
  rw [wrapEx_sat]
  constructor
  · rintro ⟨env, h⟩; rw [← uncur_surj env] at h; exact ⟨_, h⟩
  · rintro ⟨us, h⟩; exact ⟨_, h⟩

theorem refl_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    Models (pureStruct Nat) (reflSent I) ↔
      ∀ u : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) (epair u u) I.equiv := by
  unfold Models reflSent
  rw [wrapAll_sat]
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  rw [mapVars_sat]
  apply iff_of_eq
  congr 1
  funext j
  unfold epair
  by_cases h : j.val < k <;> simp [h]

theorem symm_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    Models (pureStruct Nat) (symmSent I) ↔
      ∀ u v : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) v I.dom →
        Sat (pureStruct Nat) (epair u v) I.equiv → Sat (pureStruct Nat) (epair v u) I.equiv := by
  simp only [Models, symmSent]
  rw [wrapAll_blocks]
  simp only [Sat, hd_simp, he_simp]
  constructor
  · intro h u v hu hv he
    exact h (fun b => if b.val = 0 then u else v) ⟨hu, hv⟩ he
  · intro h us hd he
    exact h _ _ hd.1 hd.2 he

theorem trans_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    Models (pureStruct Nat) (transSent I) ↔
      ∀ u v w : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) v I.dom →
        Sat (pureStruct Nat) w I.dom →
        Sat (pureStruct Nat) (epair u v) I.equiv → Sat (pureStruct Nat) (epair v w) I.equiv →
        Sat (pureStruct Nat) (epair u w) I.equiv := by
  simp only [Models, transSent]
  rw [wrapAll_blocks]
  simp only [Sat, hd_simp, he_simp]
  constructor
  · intro h u v w hu hv hw h1 h2
    exact h (fun b => if b.val = 0 then u else if b.val = 1 then v else w) ⟨hu, hv, hw⟩ ⟨h1, h2⟩
  · intro h us hd he
    exact h _ _ _ hd.1 hd.2.1 hd.2.2 he.1 he.2

theorem invPrem_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) (a : Nat)
    (W : Fin (a + a) → Fin k → Nat) : ∀ (m : Nat) (hm : m ≤ a),
      Sat (pureStruct Nat) (uncur W) (invPremise I a m hm) ↔
        ∀ t : Fin a, t.val < m →
          (Sat (pureStruct Nat) (W (Fin.castAdd a t)) I.dom ∧
            Sat (pureStruct Nat) (W (Fin.natAdd a t)) I.dom ∧
            Sat (pureStruct Nat) (epair (W (Fin.castAdd a t)) (W (Fin.natAdd a t))) I.equiv)
  | 0, _ => by simp [invPremise, Sat]
  | m + 1, hm => by
    refine (and_congr ?_ Iff.rfl).trans (fin_succ_all hm (invPrem_sat I a W m _))
    simp only [Sat, hd_simp, he_simp]
    exact Iff.rfl

theorem L2 {a k : Nat} (W : Fin (a + a) → Fin k → Nat) (j : Fin (a * k))
    (p : a * k + j.val < (a + a) * k) :
    uncur W ⟨a * k + j.val, p⟩ = uncur (fun t : Fin a => W (Fin.natAdd a t)) j := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact absurd j.isLt (by simp)
    · exact h
  unfold uncur
  show W _ _ = W (Fin.natAdd a _) _
  congr 1
  · apply Fin.ext
    show (a * k + j.val) / k = a + j.val / k
    have := Nat.mul_add_div hk a j.val
    rwa [Nat.mul_comm k a] at this
  · apply Fin.ext
    show (a * k + j.val) % k = j.val % k
    have := Nat.mul_add_mod k a j.val
    rwa [Nat.mul_comm k a] at this

theorem invRel_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) (r : Fin sig.length) :
    Models (pureStruct Nat) (invRelSent I r) ↔
      ∀ us vs : Fin (sig.get r) → Fin k → Nat,
        (∀ t, Sat (pureStruct Nat) (us t) I.dom ∧ Sat (pureStruct Nat) (vs t) I.dom ∧
          Sat (pureStruct Nat) (epair (us t) (vs t)) I.equiv) →
        Sat (pureStruct Nat) (uncur us) (I.rels r) → Sat (pureStruct Nat) (uncur vs) (I.rels r) := by
  simp only [Models, invRelSent]
  rw [wrapAll_blocks]
  have step : ∀ W : Fin (sig.get r + sig.get r) → Fin k → Nat,
      Sat (pureStruct Nat) (uncur W) (Formula.imp (invPremise I _ _ (Nat.le_refl _))
        (Formula.imp (mapVarsPure (fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt
          (Nat.mul_le_mul_right k (Nat.le_add_right _ _))⟩) (I.rels r))
          (mapVarsPure (fun j => ⟨sig.get r * k + j.val, by
            have h1 : sig.get r * k + j.val < sig.get r * k + sig.get r * k :=
              Nat.add_lt_add_left j.isLt _
            have h2 : sig.get r * k + sig.get r * k = (sig.get r + sig.get r) * k :=
              (Nat.add_mul _ _ k).symm
            exact h2 ▸ h1⟩) (I.rels r)))) ↔
      ((∀ t : Fin (sig.get r), t.val < sig.get r →
          (Sat (pureStruct Nat) (W (Fin.castAdd _ t)) I.dom ∧
            Sat (pureStruct Nat) (W (Fin.natAdd _ t)) I.dom ∧
            Sat (pureStruct Nat) (epair (W (Fin.castAdd _ t)) (W (Fin.natAdd _ t))) I.equiv)) →
        Sat (pureStruct Nat) (uncur fun t => W (Fin.castAdd _ t)) (I.rels r) →
        Sat (pureStruct Nat) (uncur fun t => W (Fin.natAdd _ t)) (I.rels r)) := by
    intro W
    apply imp_congr (invPrem_sat I _ W _ _)
    apply imp_congr
    · exact mapVars_sat' _ _ _ _ (fun j => rfl)
    · exact mapVars_sat' _ _ _ _ (fun j => L2 W j _)
  simp only [step]
  constructor
  · intro h us vs hp hl
    have := h (Fin.append us vs) (fun t _ => by
      simp only [Fin.append_left, Fin.append_right]; exact hp t)
    simp only [Fin.append_left, Fin.append_right] at this
    exact this hl
  · intro h W hp hl
    exact h _ _ (fun t => hp t t.isLt) hl

theorem allInv_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    ∀ (m : Nat) (hm : m ≤ sig.length), Sat (pureStruct Nat) Fin.elim0 (allInvSent I m hm) ↔
      ∀ r : Fin sig.length, r.val < m → Models (pureStruct Nat) (invRelSent I r)
  | 0, _ => by simp [allInvSent, Sat]
  | m + 1, hm => fin_succ_all hm (allInv_sat I m _)

theorem disj_sat {k : Nat} (env : Fin (2 * k) → Nat) :
    ∀ (i : Nat) (hi : i ≤ k) (j : Nat) (hj : j ≤ k),
      Sat (pureStruct Nat) env (disjointBlocks k i hi j hj) ↔
        ∀ x y : Fin k, (x.val + 1 < i ∨ (x.val + 1 = i ∧ y.val < j)) →
          env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ x) ≠
            env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ y)
  | 0, _, _, _ => by simp [disjointBlocks, Sat]
  | i + 1, hi, 0, _ => by
    rw [disjointBlocks, disj_sat env i _ k (Nat.le_refl k)]
    constructor
    · intro h x y hxy
      apply h
      have := y.isLt
      omega
    · intro h x y hxy
      apply h
      omega
  | i + 1, hi, j + 1, hj => by
    rw [disjointBlocks]
    simp only [Sat]
    rw [disj_sat env (i + 1) hi j (Nat.le_of_lt hj)]
    constructor
    · rintro ⟨h1, h2⟩ x y hxy
      by_cases hc : x.val = i ∧ y.val = j
      · obtain ⟨hx, hy⟩ := hc
        have ex : x = ⟨i, hi⟩ := Fin.ext hx
        have ey : y = ⟨j, hj⟩ := Fin.ext hy
        subst ex; subst ey
        exact h1
      · apply h2
        omega
    · intro h
      refine ⟨h ⟨i, hi⟩ ⟨j, hj⟩ (by simp), fun x y hxy => h x y (by omega)⟩

theorem same_sat {k : Nat} (env : Fin (2 * k) → Nat) :
    ∀ (i : Nat) (hi : i ≤ k) (j : Nat) (hj : j ≤ k),
      Sat (pureStruct Nat) env (samePatternBlocks k i hi j hj) ↔
        ∀ x y : Fin k, (x.val + 1 < i ∨ (x.val + 1 = i ∧ y.val < j)) →
          ((env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ x) =
              env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ y) →
            env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ x) =
              env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ y)) ∧
          (env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ x) =
              env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ y) →
            env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ x) =
              env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ y)))
  | 0, _, _, _ => by simp [samePatternBlocks, Sat]
  | i + 1, hi, 0, _ => by
    rw [samePatternBlocks, same_sat env i _ k (Nat.le_refl k)]
    constructor
    · intro h x y hxy
      apply h
      have := y.isLt
      omega
    · intro h x y hxy
      apply h
      omega
  | i + 1, hi, j + 1, hj => by
    rw [samePatternBlocks]
    simp only [Sat]
    rw [same_sat env (i + 1) hi j (Nat.le_of_lt hj)]
    constructor
    · rintro ⟨h1, h2⟩ x y hxy
      by_cases hc : x.val = i ∧ y.val = j
      · obtain ⟨hx, hy⟩ := hc
        have ex : x = ⟨i, hi⟩ := Fin.ext hx
        have ey : y = ⟨j, hj⟩ := Fin.ext hy
        subst ex; subst ey
        exact h1
      · apply h2
        omega
    · intro h
      refine ⟨h ⟨i, hi⟩ ⟨j, hj⟩ (by simp), fun x y hxy => h x y (by omega)⟩

@[simp] theorem disj_full {k : Nat} (us : Fin 2 → Fin k → Nat) :
    Sat (pureStruct Nat) (uncur us) (disjointBlocks k k (Nat.le_refl k) k (Nat.le_refl k)) ↔
      ∀ x y : Fin k, us ⟨0, Nat.zero_lt_two⟩ x ≠ us ⟨1, Nat.lt_succ_self 1⟩ y := by
  rw [disj_sat]
  simp only [uncur_blockIdx]
  constructor
  · intro h x y
    apply h
    have := x.isLt
    omega
  · intro h x y _
    exact h x y

@[simp] theorem same_full {k : Nat} (us : Fin 2 → Fin k → Nat) :
    Sat (pureStruct Nat) (uncur us) (samePatternBlocks k k (Nat.le_refl k) k (Nat.le_refl k)) ↔
      ∀ x y : Fin k,
        (us ⟨0, Nat.zero_lt_two⟩ x = us ⟨0, Nat.zero_lt_two⟩ y →
          us ⟨1, Nat.lt_succ_self 1⟩ x = us ⟨1, Nat.lt_succ_self 1⟩ y) ∧
        (us ⟨1, Nat.lt_succ_self 1⟩ x = us ⟨1, Nat.lt_succ_self 1⟩ y →
          us ⟨0, Nat.zero_lt_two⟩ x = us ⟨0, Nat.zero_lt_two⟩ y) := by
  rw [same_sat]
  simp only [uncur_blockIdx]
  constructor
  · intro h x y
    apply h
    have := x.isLt
    omega
  · intro h x y _
    exact h x y

theorem infQ_sat {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    Models (pureStruct Nat) (infQuotSent I) ↔
      ∃ u v : Fin k → Nat, Sat (pureStruct Nat) u I.dom ∧ Sat (pureStruct Nat) v I.dom ∧
        (∀ x y, u x ≠ v y) ∧ (∀ x y, (u x = u y → v x = v y) ∧ (v x = v y → u x = u y)) ∧
        ¬ Sat (pureStruct Nat) (epair u v) I.equiv := by
  simp only [Models, infQuotSent]
  rw [wrapEx_blocks]
  simp only [Sat, hd_simp, he_simp, disj_full, same_full]
  constructor
  · rintro ⟨us, h1, h2, h3, h4, h5⟩
    exact ⟨_, _, h1, h2, h3, h4, h5⟩
  · rintro ⟨u, v, h1, h2, h3, h4, h5⟩
    exact ⟨fun b => if b.val = 0 then u else v, h1, h2, h3, h4, h5⟩

theorem epair_pat {k : Nat} (u v u' v' : Fin k → Nat) (h1 : ∀ x y, u x = u y ↔ u' x = u' y)
    (h2 : ∀ x y, v x = v y ↔ v' x = v' y) (h3 : ∀ x y, u x = v y ↔ u' x = v' y) :
    ∀ i j, epair u v i = epair u v j ↔ epair u' v' i = epair u' v' j := by
  intro i j
  unfold epair
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj]; exact h1 _ _
  · rw [dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj]; exact h3 _ _
  · rw [dif_neg hi, dif_pos hj, dif_neg hi, dif_pos hj, eq_comm, h3, eq_comm]
  · rw [dif_neg hi, dif_neg hj, dif_neg hi, dif_neg hj]; exact h2 _ _

theorem Q_to_Inf {sig : RelSig} {k : Nat} (I : PureInterp sig k)
    (hQ : ∃ u v : Fin k → Nat, Sat (pureStruct Nat) u I.dom ∧ Sat (pureStruct Nat) v I.dom ∧
        (∀ x y, u x ≠ v y) ∧ (∀ x y, (u x = u y → v x = v y) ∧ (v x = v y → u x = u y)) ∧
        ¬ Sat (pureStruct Nat) (epair u v) I.equiv) :
    ∀ n : Nat, ∃ f : Fin n → Fin k → Nat,
      (∀ i, Sat (pureStruct Nat) (f i) I.dom) ∧
      (∀ i j, i ≠ j → ¬ Sat (pureStruct Nat) (epair (f i) (f j)) I.equiv) := by
  obtain ⟨u, v, hu, _, hdisj, hpat, hne⟩ := hQ
  intro n
  refine ⟨fun i x => Nat.pair i.val (u x), fun i => ?_, fun i j hij => ?_⟩
  · exact (patN I.dom _ _ (fun x y => by simp [Nat.pair_eq_pair])).2 hu
  · intro hE
    apply hne
    refine (patN I.equiv _ _ (epair_pat _ _ _ _ ?_ ?_ ?_)).1 hE
    · intro x y; simp [Nat.pair_eq_pair]
    · intro x y
      simp only [Nat.pair_eq_pair, true_and]
      exact ⟨(hpat x y).1, (hpat x y).2⟩
    · intro x y
      simp only [Nat.pair_eq_pair]
      constructor
      · rintro ⟨h, _⟩; exact absurd (Fin.ext h) hij
      · intro h; exact absurd h (hdisj x y)

theorem Inf_to_Q {sig : RelSig} {k : Nat} (I : PureInterp sig k)
    (hS : ∀ u v : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) v I.dom →
        Sat (pureStruct Nat) (epair u v) I.equiv → Sat (pureStruct Nat) (epair v u) I.equiv)
    (hT : ∀ u v w : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) v I.dom →
        Sat (pureStruct Nat) w I.dom →
        Sat (pureStruct Nat) (epair u v) I.equiv → Sat (pureStruct Nat) (epair v w) I.equiv →
        Sat (pureStruct Nat) (epair u w) I.equiv)
    (hInf : ∀ n : Nat, ∃ f : Fin n → Fin k → Nat,
      (∀ i, Sat (pureStruct Nat) (f i) I.dom) ∧
      (∀ i j, i ≠ j → ¬ Sat (pureStruct Nat) (epair (f i) (f j)) I.equiv)) :
    ∃ u v : Fin k → Nat, Sat (pureStruct Nat) u I.dom ∧ Sat (pureStruct Nat) v I.dom ∧
        (∀ x y, u x ≠ v y) ∧ (∀ x y, (u x = u y → v x = v y) ∧ (v x = v y → u x = u y)) ∧
        ¬ Sat (pureStruct Nat) (epair u v) I.equiv := by
  obtain ⟨f, hD, hE⟩ := hInf (Fintype.card (Fin k → Fin k → Bool) + 1)
  obtain ⟨i, j, hij, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i x y => decide (f i x = f i y)) (by simp)
  have hsame : ∀ x y, f i x = f i y ↔ f j x = f j y := by
    intro x y
    have := congrFun (congrFun hp x) y
    simpa using this
  let M := ∑ x, f i x + ∑ x, f j x + 1
  let w : Fin k → Nat := fun x => f i x + M
  have hwp : ∀ x y, w x = w y ↔ f i x = f i y := by
    intro x y; simp [w]
  have hlt1 : ∀ x, f i x < M := by
    intro x
    have := Finset.single_le_sum (f := fun x => f i x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
    simp only [M]; omega
  have hlt2 : ∀ x, f j x < M := by
    intro x
    have := Finset.single_le_sum (f := fun x => f j x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
    simp only [M]; omega
  have hd1 : ∀ x y, f i x ≠ w y := by
    intro x y h; have := hlt1 x; simp only [w] at h; omega
  have hd2 : ∀ x y, f j x ≠ w y := by
    intro x y h; have := hlt2 x; simp only [w] at h; omega
  have hDw : Sat (pureStruct Nat) w I.dom := (patN I.dom w (f i) hwp).2 (hD i)
  by_cases h1 : Sat (pureStruct Nat) (epair (f i) w) I.equiv
  · by_cases h2 : Sat (pureStruct Nat) (epair (f j) w) I.equiv
    · exact absurd (hT _ _ _ (hD i) hDw (hD j) h1 (hS _ _ (hD j) hDw h2)) (hE i j hij)
    · exact ⟨f j, w, hD j, hDw, hd2,
        fun x y => ⟨fun h => (hwp x y).2 ((hsame x y).2 h),
          fun h => (hsame x y).1 ((hwp x y).1 h)⟩, h2⟩
  · exact ⟨f i, w, hD i, hDw, hd1, fun x y => ⟨fun h => (hwp x y).2 h, fun h => (hwp x y).1 h⟩, h1⟩

theorem part3 (sig : RelSig) (k : Nat) (I : PureInterp sig k) :
    isValidPureInterp I = true ↔ IsValidInfiniteInterp I := by
  have hdec : isValidPureInterp I = true ↔ Models (pureStruct Nat) (validInterpSent I) :=
    part2 Nat natInf _
  rw [hdec]
  have e : Models (pureStruct Nat) (validInterpSent I) ↔
      Models (pureStruct Nat) (reflSent I) ∧ Models (pureStruct Nat) (symmSent I) ∧
      Models (pureStruct Nat) (transSent I) ∧
      Sat (pureStruct Nat) Fin.elim0 (allInvSent I sig.length (Nat.le_refl sig.length)) ∧
      Models (pureStruct Nat) (infQuotSent I) := Iff.rfl
  rw [e, refl_sat, symm_sat, trans_sat, allInv_sat, infQ_sat]
  simp only [invRel_sat]
  constructor
  · rintro ⟨hR, hS, hT, hI, hQ⟩
    exact ⟨hR, hS, hT, fun r => hI r r.isLt, Q_to_Inf I hQ⟩
  · rintro ⟨hR, hS, hT, hI, hInf⟩
    exact ⟨hR, hS, hT, fun r _ => hI r, Inf_to_Q I hS hT hInf⟩

end OMA.P_mo_258306

open OMA.P_mo_258306
theorem OMA.solution : type_of% @OMA.S_mo_258306.main := by
  refine ⟨fun sig φ => part1 sig φ, part2, fun sig k I => part3 sig k I, fun sig I => part4 I,
    (part4 kInfInterp).1, (part4 kInfInterp).2, ?_, ?_⟩
  · intro h
    exact Nat.zero_ne_one h
  · intro h
    exact h rfl
