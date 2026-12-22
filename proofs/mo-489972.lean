import OMAStatements.S_mo_489972
import Mathlib

open OMA.S_mo_489972
open FirstOrder

namespace OMA.P_mo_489972

universe u

section Definability

variable {M : Type u} (E : M → M → Prop)

private def mapTerm {α β : Type} (f : α → β) : ZLang.Term α → ZLang.Term β
  | .var x => .var (f x)
  | .func fn _ => nomatch fn

private lemma realize_mapTerm {α β : Type} (f : α → β) (g : β → M) (t : ZLang.Term α) :
    @FirstOrder.Language.Term.realize ZLang M (interpretation E) β g (mapTerm f t) =
    @FirstOrder.Language.Term.realize ZLang M (interpretation E) α (g ∘ f) t := by
  cases t with
  | var x => rfl
  | func fn _ => exact nomatch fn

private def mapBF {α β : Type} : ∀ {k m : ℕ}, (α → β) → (Fin k → Fin m) →
    ZLang.BoundedFormula α k → ZLang.BoundedFormula β m
  | _, _, _, _, .falsum => .falsum
  | _, _, fp, fv, .equal t₁ t₂ =>
      .equal (mapTerm (Sum.map fp fv) t₁) (mapTerm (Sum.map fp fv) t₂)
  | _, _, fp, fv, .rel r ts =>
      .rel r (fun i => mapTerm (Sum.map fp fv) (ts i))
  | _, _, fp, fv, .imp φ ψ => .imp (mapBF fp fv φ) (mapBF fp fv ψ)
  | _, _, fp, fv, .all φ =>
      .all (mapBF fp (Fin.snoc (Fin.castSucc ∘ fv) (Fin.last _)) φ)

private lemma realize_mapBF {α β : Type} {k m : ℕ} (fp : α → β) (fv : Fin k → Fin m)
    (φ : ZLang.BoundedFormula α k) (p : β → M) (v : Fin m → M) :
    @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) β m
      (mapBF fp fv φ) p v ↔
    @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) α k
      φ (p ∘ fp) (v ∘ fv) := by
  let _ : ZLang.Structure M := interpretation E
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
      change (mapTerm (Sum.map fp fv) t₁).realize (Sum.elim p v) =
             (mapTerm (Sum.map fp fv) t₂).realize (Sum.elim p v) ↔
             t₁.realize (Sum.elim (p ∘ fp) (v ∘ fv)) =
             t₂.realize (Sum.elim (p ∘ fp) (v ∘ fv))
      have heq : Sum.elim p v ∘ Sum.map fp fv = Sum.elim (p ∘ fp) (v ∘ fv) := by
        ext x; cases x <;> rfl
      rw [realize_mapTerm E, realize_mapTerm E, heq]
  | rel r ts =>
      cases r
      change E ((mapTerm (Sum.map fp fv) (ts 0)).realize (Sum.elim p v))
               ((mapTerm (Sum.map fp fv) (ts 1)).realize (Sum.elim p v)) ↔
             E ((ts 0).realize (Sum.elim (p ∘ fp) (v ∘ fv)))
               ((ts 1).realize (Sum.elim (p ∘ fp) (v ∘ fv)))
      have heq : Sum.elim p v ∘ Sum.map fp fv = Sum.elim (p ∘ fp) (v ∘ fv) := by
        ext x; cases x <;> rfl
      rw [realize_mapTerm E, realize_mapTerm E, heq]
  | imp φ ψ ih₁ ih₂ =>
      exact imp_congr (ih₁ fv v) (ih₂ fv v)
  | all φ ih =>
      refine forall_congr' (fun a => ?_)
      have hcomp : Fin.snoc v a ∘ Fin.snoc (Fin.castSucc ∘ fv) (Fin.last _) = Fin.snoc (v ∘ fv) a := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Function.comp]
      simpa [hcomp] using ih (Fin.snoc (Fin.castSucc ∘ fv) (Fin.last _)) (Fin.snoc v a)

/-- A predicate on `Fin k → M` is first-order definable with parameters in `(M, E)`. -/
def Definable (k : ℕ) (P : (Fin k → M) → Prop) : Prop :=
  ∃ (n : ℕ) (φ : ZLang.BoundedFormula (Fin n) k) (p : Fin n → M),
    ∀ v, realizes E φ p v ↔ P v

variable {E}

lemma Definable.iff {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (h : ∀ v, P v ↔ Q v) : Definable E k Q := by
  rcases hP with ⟨n, φ, p, hφ⟩
  exact ⟨n, φ, p, fun v => (hφ v).trans (h v)⟩

lemma Definable.comp {k m : ℕ} {P : (Fin k → M) → Prop} (σ : Fin k → Fin m)
    (hP : Definable E k P) : Definable E m (fun v => P (v ∘ σ)) := by
  rcases hP with ⟨n, φ, p, hφ⟩
  refine ⟨n, mapBF id σ φ, p, fun v => ?_⟩
  rw [realizes, realize_mapBF]
  exact hφ (v ∘ σ)

lemma Definable.false (k : ℕ) : Definable E k (fun _ => False) :=
  ⟨0, .falsum, Fin.elim0, fun _ => Iff.rfl⟩

lemma Definable.true (k : ℕ) : Definable E k (fun _ => True) :=
  ⟨0, .imp .falsum .falsum, Fin.elim0, fun _ => by simp [realizes, FirstOrder.Language.BoundedFormula.Realize]⟩

lemma Definable.mem {k : ℕ} (i j : Fin k) : Definable E k (fun v => E (v i) (v j)) :=
  ⟨0, .rel MemSymbol.mem ![.var (.inr i), .var (.inr j)], Fin.elim0, fun _ => Iff.rfl⟩

lemma Definable.eq {k : ℕ} (i j : Fin k) : Definable E k (fun v => v i = v j) :=
  ⟨0, .equal (.var (.inr i)) (.var (.inr j)), Fin.elim0, fun _ => Iff.rfl⟩

lemma Definable.const_eq {k : ℕ} (i : Fin k) (c : M) : Definable E k (fun v => v i = c) :=
  ⟨1, .equal (.var (.inr i)) (.var (.inl 0)), ![c], fun _ => Iff.rfl⟩

lemma Definable.const_mem_l {k : ℕ} (c : M) (i : Fin k) : Definable E k (fun v => E c (v i)) :=
  ⟨1, .rel MemSymbol.mem ![.var (.inl 0), .var (.inr i)], ![c], fun _ => Iff.rfl⟩

lemma Definable.const_mem_r {k : ℕ} (i : Fin k) (c : M) : Definable E k (fun v => E (v i) c) :=
  ⟨1, .rel MemSymbol.mem ![.var (.inr i), .var (.inl 0)], ![c], fun _ => Iff.rfl⟩

lemma Definable.imp {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v → Q v) := by
  rcases hP with ⟨n₁, φ₁, p₁, h₁⟩
  rcases hQ with ⟨n₂, φ₂, p₂, h₂⟩
  let p : Fin (n₁ + n₂) → M := Fin.append p₁ p₂
  let φ₁' := mapBF (Fin.castAdd n₂) id φ₁
  let φ₂' := mapBF (Fin.natAdd n₁) id φ₂
  refine ⟨n₁ + n₂, .imp φ₁' φ₂', p, fun v => ?_⟩
  change (@FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) _ _ φ₁' p v →
          @FirstOrder.Language.BoundedFormula.Realize ZLang M (interpretation E) _ _ φ₂' p v) ↔
         (P v → Q v)
  simp only [φ₁', φ₂', realize_mapBF]
  have hp1 : p ∘ Fin.castAdd n₂ = p₁ := by ext i; simp [p]
  have hp2 : p ∘ Fin.natAdd n₁ = p₂ := by ext i; simp [p]
  rw [hp1, hp2]
  exact imp_congr (h₁ v) (h₂ v)

lemma Definable.not {k : ℕ} {P : (Fin k → M) → Prop}
    (hP : Definable E k P) : Definable E k (fun v => ¬ P v) :=
  hP.imp (Definable.false k)

lemma Definable.and {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v ∧ Q v) :=
  (hP.imp hQ.not).not.iff (fun _ => by tauto)

lemma Definable.or {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v ∨ Q v) :=
  (hP.not.imp hQ).iff (fun _ => by tauto)

lemma Definable.biimp {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable E k P) (hQ : Definable E k Q) : Definable E k (fun v => P v ↔ Q v) :=
  ((hP.imp hQ).and (hQ.imp hP)).iff (fun _ => by tauto)

lemma Definable.all {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) : Definable E k (fun v => ∀ x, P (Fin.snoc v x)) := by
  rcases hP with ⟨n, φ, p, hφ⟩
  refine ⟨n, .all φ, p, fun v => ?_⟩
  exact forall_congr' (fun x => hφ (Fin.snoc v x))

lemma Definable.ex {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) : Definable E k (fun v => ∃ x, P (Fin.snoc v x)) :=
  (hP.not.all.not).iff (fun _ => by push Not; rfl)

lemma Definable.fixLast {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) (c : M) : Definable E k (fun v => P (Fin.snoc v c)) := by
  have h := (Definable.const_eq (Fin.last k) c).and hP
  refine h.ex.iff (fun v => ?_)
  constructor
  · rintro ⟨x, hx, hPx⟩
    have hxc : x = c := by simpa using hx
    rwa [hxc] at hPx
  · intro hPc
    exact ⟨c, by simp, hPc⟩

lemma Definable.exUnique {k : ℕ} {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable E (k + 1) P) : Definable E k (fun v => ∃! x, P (Fin.snoc v x)) := by
  have h1 : Definable E (k + 1) (fun v => P v ∧ ∀ y, P (Fin.snoc (Fin.init v) y) → y = v (Fin.last k)) := by
    refine hP.and ?_
    have hPy : Definable E (k + 2) (fun w => P (Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (k + 1))))) := by
      let σ : Fin (k + 1) → Fin (k + 2) :=
        Fin.snoc (fun i : Fin k => (i.castSucc).castSucc) (Fin.last (k + 1))
      refine (hP.comp σ).iff (fun w => ?_)
      have hcomp : w ∘ σ = Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (k + 1))) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [σ]
        · intro j; simp [σ, Fin.init]
      rw [hcomp]
    have heq : Definable E (k + 2) (fun w => w (Fin.last (k + 1)) = w ((Fin.last k).castSucc)) :=
      Definable.eq (Fin.last (k + 1)) ((Fin.last k).castSucc)
    refine (hPy.imp heq).all.iff (fun v => ?_)
    refine forall_congr' (fun y => ?_)
    have hinit : Fin.init (Fin.snoc (α := fun _ => M) v y) = v := by ext i; simp [Fin.init]
    simp [hinit]
  refine h1.ex.iff (fun v => ?_)
  constructor
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, hx, fun y hy => by
      have hinit : Fin.init (Fin.snoc (α := fun _ => M) v x) = v := by ext i; simp [Fin.init]
      have := huniq y (by rwa [hinit])
      simpa using this⟩
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, hx, fun y hy => by
      have hinit : Fin.init (Fin.snoc (α := fun _ => M) v x) = v := by ext i; simp [Fin.init]
      rw [hinit] at hy
      simpa using huniq y hy⟩

lemma Definable.rel1 {k : ℕ} {P : M → Prop}
    (hP : Definable E 1 (fun v => P (v 0))) (i : Fin k) :
    Definable E k (fun v => P (v i)) :=
  (hP.comp ![i]).iff (fun _ => by simp [Function.comp])

lemma Definable.rel2 {k : ℕ} {R : M → M → Prop}
    (hR : Definable E 2 (fun v => R (v 0) (v 1))) (i j : Fin k) :
    Definable E k (fun v => R (v i) (v j)) :=
  (hR.comp ![i, j]).iff (fun _ => by simp [Function.comp])

lemma Definable.rel3 {k : ℕ} {R : M → M → M → Prop}
    (hR : Definable E 3 (fun v => R (v 0) (v 1) (v 2))) (i j l : Fin k) :
    Definable E k (fun v => R (v i) (v j) (v l)) :=
  (hR.comp ![i, j, l]).iff (fun _ => by simp [Function.comp])

lemma Definable.rel4 {k : ℕ} {R : M → M → M → M → Prop}
    (hR : Definable E 4 (fun v => R (v 0) (v 1) (v 2) (v 3))) (i₁ i₂ i₃ i₄ : Fin k) :
    Definable E k (fun v => R (v i₁) (v i₂) (v i₃) (v i₄)) :=
  (hR.comp ![i₁, i₂, i₃, i₄]).iff (fun _ => by simp [Function.comp])

end Definability

section BasicZF

variable {M : Type u} {E : M → M → Prop}

lemma zf_ext (hZF : modelsZF E) {a b : M} (h : ∀ x, E x a ↔ E x b) : a = b :=
  hZF.2.1 a b h

lemma zf_exists_empty (hZF : modelsZF E) : ∃ a, empty E a := hZF.2.2.1
lemma zf_exists_upair (hZF : modelsZF E) (a b : M) : ∃ c, upair E a b c := hZF.2.2.2.1 a b
lemma zf_exists_union (hZF : modelsZF E) (a : M) : ∃ b, ∀ x, E x b ↔ ∃ z, E z a ∧ E x z :=
  hZF.2.2.2.2.1 a
lemma zf_exists_powers (hZF : modelsZF E) (a : M) : ∃ b, powers E a b := hZF.2.2.2.2.2.1 a
lemma zf_exists_inf (hZF : modelsZF E) :
    ∃ a, (∃ z, empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, successor E x y ∧ E y a :=
  hZF.2.2.2.2.2.2.1
lemma zf_reg (hZF : modelsZF E) {a : M} (hne : ∃ x, E x a) :
    ∃ b, E b a ∧ ∀ x, E x a → ¬ E x b :=
  hZF.2.2.2.2.2.2.2.1 a hne

lemma zf_sep (hZF : modelsZF E) (P : M → Prop)
    (hP : Definable E 1 (fun v => P (v 0))) (a : M) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  rcases hP with ⟨n, φ, p, hφ⟩
  obtain ⟨b, hb⟩ := hZF.2.2.2.2.2.2.2.2.1 n φ p a
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => hφ ![x])⟩

lemma zf_repl (hZF : modelsZF E) (R : M → M → Prop)
    (hR : Definable E 2 (fun v => R (v 0) (v 1))) (a : M)
    (hfun : ∀ x, E x a → ∃! y, R x y) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  rcases hR with ⟨n, φ, p, hφ⟩
  obtain ⟨b, hb⟩ := hZF.2.2.2.2.2.2.2.2.2 n φ p a (fun x hx => by
    obtain ⟨y, hy, huniq⟩ := hfun x hx
    exact ⟨y, (hφ ![x, y]).mpr hy, fun y' hy' => huniq y' ((hφ ![x, y']).mp hy')⟩)
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => hφ ![x, y])⟩

-- Standard definable predicates
lemma def_sub : Definable E 2 (fun v => sub E (v 0) (v 1)) := by
  have h : Definable E 3 (fun v => E (v 2) (v 0) → E (v 2) (v 1)) :=
    (Definable.mem 2 0).imp (Definable.mem 2 1)
  exact h.all.iff (fun v => by simp [sub, Fin.snoc])

lemma def_empty : Definable E 1 (fun v => empty E (v 0)) := by
  have h : Definable E 2 (fun v => ¬ E (v 1) (v 0)) := (Definable.mem 1 0).not
  exact h.all.iff (fun v => by simp [empty, Fin.snoc])

lemma def_upair : Definable E 3 (fun v => upair E (v 0) (v 1) (v 2)) := by
  have h : Definable E 4 (fun v => E (v 3) (v 2) ↔ v 3 = v 0 ∨ v 3 = v 1) :=
    (Definable.mem 3 2).biimp ((Definable.eq 3 0).or (Definable.eq 3 1))
  exact h.all.iff (fun v => by simp [upair, Fin.snoc]; rfl)

lemma def_powers : Definable E 2 (fun v => powers E (v 0) (v 1)) := by
  have h : Definable E 3 (fun v => E (v 2) (v 1) ↔ sub E (v 2) (v 0)) :=
    (Definable.mem 2 1).biimp (def_sub.rel2 2 0)
  exact h.all.iff (fun v => by simp [powers, Fin.snoc])

lemma def_successor : Definable E 2 (fun v => successor E (v 0) (v 1)) := by
  have h : Definable E 3 (fun v => E (v 2) (v 1) ↔ E (v 2) (v 0) ∨ v 2 = v 0) :=
    (Definable.mem 2 1).biimp ((Definable.mem 2 0).or (Definable.eq 2 0))
  exact h.all.iff (fun v => by simp [successor, Fin.snoc])

lemma def_pair : Definable E 3 (fun v => pair E (v 0) (v 1) (v 2)) := by
  have h : Definable E 5 (fun v => upair E (v 0) (v 0) (v 3) ∧ upair E (v 0) (v 1) (v 4) ∧ upair E (v 3) (v 4) (v 2)) :=
    (def_upair.rel3 0 0 3).and ((def_upair.rel3 0 1 4).and (def_upair.rel3 3 4 2))
  exact h.ex.ex.iff (fun v => by simp [pair, Fin.snoc]; rfl)

lemma def_val : Definable E 3 (fun v => val E (v 0) (v 1) (v 2)) := by
  have h : Definable E 4 (fun v => E (v 3) (v 0) ∧ pair E (v 1) (v 2) (v 3)) :=
    (Definable.mem 3 0).and (def_pair.rel3 1 2 3)
  exact h.ex.iff (fun v => by simp [val, Fin.snoc]; rfl)

lemma def_graph : Definable E 2 (fun v => graph E (v 0) (v 1)) := by
  have h1 : Definable E 2 (fun v => ∀ x, E x (v 1) → ∃! y, val E (v 0) x y) := by
    have inner : Definable E 3 (fun w => E (w 2) (w 1) → ∃! y, val E (w 0) (w 2) y) := by
      refine (Definable.mem 2 1).imp ?_
      have hval : Definable E 4 (fun u => val E (u 0) (u 2) (u 3)) := def_val.rel3 0 2 3
      exact hval.exUnique.iff (fun w => by simp [Fin.snoc]; rfl)
    exact inner.all.iff (fun v => by simp [Fin.snoc])
  have h2 : Definable E 2 (fun v => ∀ t, E t (v 0) → ∃ x, ∃ y, E x (v 1) ∧ pair E x y t) := by
    have inner : Definable E 5 (fun u => E (u 3) (u 1) ∧ pair E (u 3) (u 4) (u 2)) :=
      (Definable.mem 3 1).and (def_pair.rel3 3 4 2)
    have h2' : Definable E 3 (fun w => E (w 2) (w 0) → ∃ x, ∃ y, E x (w 1) ∧ pair E x y (w 2)) :=
      (Definable.mem 2 0).imp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))
    exact h2'.all.iff (fun v => by simp [Fin.snoc])
  exact (h1.and h2).iff (fun v => by simp [graph])

lemma def_injects : Definable E 2 (fun v => injects E (v 0) (v 1)) := by
  have h1 : Definable E 3 (fun w => graph E (w 2) (w 0)) := def_graph.rel2 2 0
  have h2 : Definable E 3 (fun w => ∀ x, ∀ y, val E (w 2) x y → E y (w 1)) := by
    have inner : Definable E 5 (fun u => val E (u 2) (u 3) (u 4) → E (u 4) (u 1)) :=
      (def_val.rel3 2 3 4).imp (Definable.mem 4 1)
    exact inner.all.all.iff (fun w => by simp [Fin.snoc]; rfl)
  have h3 : Definable E 3 (fun w => ∀ x, ∀ x', ∀ y, val E (w 2) x y → val E (w 2) x' y → x = x') := by
    have inner : Definable E 6 (fun u => val E (u 2) (u 3) (u 5) → val E (u 2) (u 4) (u 5) → u 3 = u 4) :=
      (def_val.rel3 2 3 5).imp ((def_val.rel3 2 4 5).imp (Definable.eq 3 4))
    exact inner.all.all.all.iff (fun w => by simp [Fin.snoc]; rfl)
  exact (h1.and (h2.and h3)).ex.iff (fun v => by simp [injects, Fin.snoc])

lemma def_ordinal : Definable E 1 (fun v => ordinal E (v 0)) := by
  have h1 : Definable E 1 (fun v => ∀ x, E x (v 0) → sub E x (v 0)) :=
    ((Definable.mem 1 0).imp (def_sub.rel2 1 0)).all.iff (fun v => by simp [Fin.snoc])
  have h2 : Definable E 1 (fun v => ∀ x, ∀ y, ∀ z, E x (v 0) → E y (v 0) → E z (v 0) → E x y → E y z → E x z) := by
    have inner : Definable E 4 (fun u => E (u 1) (u 0) → E (u 2) (u 0) → E (u 3) (u 0) → E (u 1) (u 2) → E (u 2) (u 3) → E (u 1) (u 3)) :=
      (Definable.mem 1 0).imp ((Definable.mem 2 0).imp ((Definable.mem 3 0).imp
        ((Definable.mem 1 2).imp ((Definable.mem 2 3).imp (Definable.mem 1 3)))))
    exact inner.all.all.all.iff (fun v => by simp [Fin.snoc])
  have h3 : Definable E 1 (fun v => ∀ x, ∀ y, E x (v 0) → E y (v 0) → E x y ∨ x = y ∨ E y x) := by
    have inner : Definable E 3 (fun u => E (u 1) (u 0) → E (u 2) (u 0) → E (u 1) (u 2) ∨ u 1 = u 2 ∨ E (u 2) (u 1)) :=
      (Definable.mem 1 0).imp ((Definable.mem 2 0).imp
        ((Definable.mem 1 2).or ((Definable.eq 1 2).or (Definable.mem 2 1))))
    exact inner.all.all.iff (fun v => by simp [Fin.snoc])
  exact (h1.and (h2.and h3)).iff (fun v => by simp [ordinal])

-- Convenient noncomputable set constructors inside (M, E)
noncomputable def emp (hZF : modelsZF E) : M := (zf_exists_empty hZF).choose
lemma emp_spec (hZF : modelsZF E) : ∀ x, ¬ E x (emp hZF) := (zf_exists_empty hZF).choose_spec

noncomputable def up (hZF : modelsZF E) (a b : M) : M := (zf_exists_upair hZF a b).choose
lemma mem_up (hZF : modelsZF E) {a b x : M} : E x (up hZF a b) ↔ x = a ∨ x = b :=
  (zf_exists_upair hZF a b).choose_spec x

noncomputable def sng (hZF : modelsZF E) (a : M) : M := up hZF a a
lemma mem_sng (hZF : modelsZF E) {a x : M} : E x (sng hZF a) ↔ x = a := by
  rw [sng, mem_up hZF, or_self]

noncomputable def pr (hZF : modelsZF E) (a b : M) : M := up hZF (sng hZF a) (up hZF a b)
lemma pr_pair (hZF : modelsZF E) (a b : M) : pair E a b (pr hZF a b) :=
  ⟨sng hZF a, up hZF a b, fun _ => mem_up hZF, fun _ => mem_up hZF, fun _ => mem_up hZF⟩

lemma pair_eq (hZF : modelsZF E) {a b t : M} (h : pair E a b t) : t = pr hZF a b := by
  rcases h with ⟨s, d, hs, hd, ht⟩
  have hs' : s = sng hZF a := zf_ext hZF (fun x => (hs x).trans (mem_up hZF).symm)
  have hd' : d = up hZF a b := zf_ext hZF (fun x => (hd x).trans (mem_up hZF).symm)
  subst hs'; subst hd'
  exact zf_ext hZF (fun x => (ht x).trans (mem_up hZF).symm)

lemma pair_iff (hZF : modelsZF E) {a b t : M} : pair E a b t ↔ t = pr hZF a b :=
  ⟨pair_eq hZF, fun h => h ▸ pr_pair hZF a b⟩

lemma pair_inj (hZF : modelsZF E) {a b a' b' : M} (h : pr hZF a b = pr hZF a' b') :
    a = a' ∧ b = b' := by
  have h1 : E (sng hZF a) (pr hZF a' b') := h ▸ (mem_up hZF).mpr (Or.inl rfl)
  have h2 : E (up hZF a b) (pr hZF a' b') := h ▸ (mem_up hZF).mpr (Or.inr rfl)
  have h3 : E (sng hZF a') (pr hZF a b) := h.symm ▸ (mem_up hZF).mpr (Or.inl rfl)
  have h4 : E (up hZF a' b') (pr hZF a b) := h.symm ▸ (mem_up hZF).mpr (Or.inr rfl)
  rw [pr, mem_up hZF] at h1 h2 h3 h4
  have ha : a = a' := by
    rcases h1 with h1 | h1
    · have : E a (sng hZF a') := h1 ▸ (mem_sng hZF).mpr rfl
      exact (mem_sng hZF).mp this
    · have : E a' (sng hZF a) := h1.symm ▸ (mem_up hZF).mpr (Or.inl rfl)
      exact ((mem_sng hZF).mp this).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases h2 with h2 | h2
  · have hb : b = a := by
      have : E b (sng hZF a) := h2 ▸ (mem_up hZF).mpr (Or.inr rfl)
      exact (mem_sng hZF).mp this
    subst hb
    rcases h4 with h4 | h4
    · have : E b' (sng hZF b) := h4 ▸ (mem_up hZF).mpr (Or.inr rfl)
      exact ((mem_sng hZF).mp this).symm
    · have : E b' (up hZF b b) := h4 ▸ (mem_up hZF).mpr (Or.inr rfl)
      rw [mem_up hZF, or_self] at this; exact this.symm
  · have : E b (up hZF a b') := h2 ▸ (mem_up hZF).mpr (Or.inr rfl)
    rw [mem_up hZF] at this
    rcases this with rfl | rfl
    · have : E b' (up hZF b b) := h2.symm ▸ (mem_up hZF).mpr (Or.inr rfl)
      rw [mem_up hZF, or_self] at this; exact this.symm
    · rfl

lemma val_iff (hZF : modelsZF E) {f a b : M} : val E f a b ↔ E (pr hZF a b) f := by
  constructor
  · rintro ⟨t, ht, hp⟩; rwa [pair_eq hZF hp] at ht
  · intro h; exact ⟨pr hZF a b, h, pr_pair hZF a b⟩

noncomputable def un (hZF : modelsZF E) (a : M) : M := (zf_exists_union hZF a).choose
lemma mem_un (hZF : modelsZF E) {a x : M} : E x (un hZF a) ↔ ∃ z, E z a ∧ E x z :=
  (zf_exists_union hZF a).choose_spec x

noncomputable def bun (hZF : modelsZF E) (a b : M) : M := un hZF (up hZF a b)
lemma mem_bun (hZF : modelsZF E) {a b x : M} : E x (bun hZF a b) ↔ E x a ∨ E x b := by
  rw [bun, mem_un hZF]
  constructor
  · rintro ⟨z, hz, hx⟩; rw [mem_up hZF] at hz; rcases hz with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
  · rintro (h | h)
    · exact ⟨a, (mem_up hZF).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (mem_up hZF).mpr (Or.inr rfl), h⟩

noncomputable def pow (hZF : modelsZF E) (a : M) : M := (zf_exists_powers hZF a).choose
lemma mem_pow (hZF : modelsZF E) {a x : M} : E x (pow hZF a) ↔ sub E x a :=
  (zf_exists_powers hZF a).choose_spec x

noncomputable def suc (hZF : modelsZF E) (a : M) : M := bun hZF a (sng hZF a)
lemma mem_suc (hZF : modelsZF E) {a x : M} : E x (suc hZF a) ↔ E x a ∨ x = a := by
  rw [suc, mem_bun hZF, mem_sng hZF]

lemma suc_successor (hZF : modelsZF E) (a : M) : successor E a (suc hZF a) :=
  fun _ => mem_suc hZF

lemma zf_exists_cart (hZF : modelsZF E) (a b : M) :
    ∃ c, ∀ t, E t c ↔ ∃ x y, E x a ∧ E y b ∧ t = pr hZF x y := by
  let P : M → Prop := fun t => ∃ x, ∃ y, E x a ∧ E y b ∧ pair E x y t
  have hP : Definable E 1 (fun v => P (v 0)) := by
    have inner : Definable E 3 (fun w => E (w 1) a ∧ E (w 2) b ∧ pair E (w 1) (w 2) (w 0)) :=
      (Definable.const_mem_r 1 a).and ((Definable.const_mem_r 2 b).and (def_pair.rel3 1 2 0))
    exact inner.ex.ex.iff (fun v => by simp [P, Fin.snoc])
  obtain ⟨c, hc⟩ := zf_sep hZF P hP (pow hZF (pow hZF (bun hZF a b)))
  refine ⟨c, fun t => ?_⟩
  rw [hc]
  constructor
  · rintro ⟨_, x, y, hx, hy, hp⟩
    exact ⟨x, y, hx, hy, pair_eq hZF hp⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨?_, x, y, hx, hy, pr_pair hZF x y⟩
    rw [mem_pow hZF]
    intro u hu
    rw [pr, mem_up hZF] at hu
    rw [mem_pow hZF]
    intro z hz
    rcases hu with rfl | rfl
    · rw [mem_sng hZF] at hz; subst hz; exact (mem_bun hZF).mpr (Or.inl hx)
    · rw [mem_up hZF] at hz; rcases hz with rfl | rfl
      · exact (mem_bun hZF).mpr (Or.inl hx)
      · exact (mem_bun hZF).mpr (Or.inr hy)

noncomputable def cart (hZF : modelsZF E) (a b : M) : M := (zf_exists_cart hZF a b).choose
lemma mem_cart (hZF : modelsZF E) {a b t : M} :
    E t (cart hZF a b) ↔ ∃ x y, E x a ∧ E y b ∧ t = pr hZF x y :=
  (zf_exists_cart hZF a b).choose_spec t

lemma pr_mem_cart (hZF : modelsZF E) {a b x y : M} (hx : E x a) (hy : E y b) :
    E (pr hZF x y) (cart hZF a b) :=
  (mem_cart hZF).mpr ⟨x, y, hx, hy, rfl⟩

noncomputable def dsum (hZF : modelsZF E) (a b : M) : M :=
  bun hZF (cart hZF (sng hZF (emp hZF)) a) (cart hZF (sng hZF (suc hZF (emp hZF))) b)

lemma zf_repl_graph (hZF : modelsZF E) (R : M → M → Prop)
    (hR : Definable E 2 (fun v => R (v 0) (v 1))) (a : M)
    (hfun : ∀ x, E x a → ∃! y, R x y) :
    ∃ f, graph E f a ∧ ∀ x y, val E f x y ↔ E x a ∧ R x y := by
  let R' : M → M → Prop := fun x t => ∃ y, R x y ∧ pair E x y t
  have hR' : Definable E 2 (fun v => R' (v 0) (v 1)) := by
    have inner : Definable E 3 (fun w => R (w 0) (w 2) ∧ pair E (w 0) (w 2) (w 1)) :=
      (hR.rel2 0 2).and (def_pair.rel3 0 2 1)
    exact inner.ex.iff (fun v => by simp [R', Fin.snoc])
  obtain ⟨f, hf⟩ := zf_repl hZF R' hR' a (fun x hx => by
    obtain ⟨y, hy, huniq⟩ := hfun x hx
    refine ⟨pr hZF x y, ⟨y, hy, pr_pair hZF x y⟩, ?_⟩
    rintro t ⟨y', hy', hp⟩
    rw [pair_eq hZF hp, huniq y' hy'])
  have hval : ∀ x y, val E f x y ↔ E x a ∧ R x y := by
    intro x y
    rw [val_iff hZF, hf]
    constructor
    · rintro ⟨x', hx', y', hy', hp⟩
      have hpeq := pair_eq hZF hp
      obtain ⟨rfl, rfl⟩ := pair_inj hZF hpeq
      exact ⟨hx', hy'⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x, hx, y, hy, pr_pair hZF x y⟩
  refine ⟨f, ⟨?_, ?_⟩, hval⟩
  · intro x hx
    obtain ⟨y, hy, huniq⟩ := hfun x hx
    exact ⟨y, (hval x y).mpr ⟨hx, hy⟩, fun y' hy' => huniq y' ((hval x y').mp hy').2⟩
  · intro t ht
    rw [hf] at ht
    rcases ht with ⟨x, hx, y, _, hp⟩
    exact ⟨x, y, hx, hp⟩

lemma graph_val_dom (hZF : modelsZF E) {f a x y : M} (hg : graph E f a) (hv : val E f x y) :
    E x a := by
  rcases hv with ⟨t, ht, hp⟩
  obtain ⟨x', y', hx', hp'⟩ := hg.2 t ht
  have heq : pr hZF x y = pr hZF x' y' := (pair_eq hZF hp).symm.trans (pair_eq hZF hp')
  obtain ⟨rfl, _⟩ := pair_inj hZF heq
  exact hx'

lemma graph_val_uniq (hZF : modelsZF E) {f a x y y' : M} (hg : graph E f a)
    (h1 : val E f x y) (h2 : val E f x y') : y = y' := by
  have hx := graph_val_dom hZF hg h1
  obtain ⟨z, _, huniq⟩ := hg.1 x hx
  exact (huniq y h1).trans (huniq y' h2).symm

lemma graph_ext (hZF : modelsZF E) {f g a : M} (hf : graph E f a) (hg : graph E g a)
    (h : ∀ x y, val E f x y ↔ val E g x y) : f = g := by
  refine zf_ext hZF (fun t => ⟨?_, ?_⟩)
  · intro ht
    obtain ⟨x, y, _, hp⟩ := hf.2 t ht
    have hv : val E f x y := ⟨t, ht, hp⟩
    rw [h, val_iff hZF] at hv
    rwa [pair_eq hZF hp]
  · intro ht
    obtain ⟨x, y, _, hp⟩ := hg.2 t ht
    have hv : val E g x y := ⟨t, ht, hp⟩
    rw [← h, val_iff hZF] at hv
    rwa [pair_eq hZF hp]

lemma injects_refl (hZF : modelsZF E) (a : M) : injects E a a := by
  obtain ⟨f, hg, hv⟩ := zf_repl_graph hZF (fun x y => y = x) (Definable.eq 1 0) a
    (fun x _ => ⟨x, rfl, fun _ h => h⟩)
  refine ⟨f, hg, ?_, ?_⟩
  · intro x y h; obtain ⟨hx, hyx⟩ := (hv x y).mp h; rwa [hyx]
  · intro x x' y h1 h2
    obtain ⟨_, h1'⟩ := (hv x y).mp h1
    obtain ⟨_, h2'⟩ := (hv x' y).mp h2
    exact h1'.symm.trans h2'

lemma injects_of_sub (hZF : modelsZF E) {a b : M} (hsub : sub E a b) : injects E a b := by
  obtain ⟨f, hg, hv⟩ := zf_repl_graph hZF (fun x y => y = x) (Definable.eq 1 0) a
    (fun x _ => ⟨x, rfl, fun _ h => h⟩)
  refine ⟨f, hg, ?_, ?_⟩
  · intro x y h; obtain ⟨hx, hyx⟩ := (hv x y).mp h; rw [hyx]; exact hsub x hx
  · intro x x' y h1 h2
    obtain ⟨_, h1'⟩ := (hv x y).mp h1
    obtain ⟨_, h2'⟩ := (hv x' y).mp h2
    exact h1'.symm.trans h2'

lemma injects_trans (hZF : modelsZF E) {a b c : M}
    (hab : injects E a b) (hbc : injects E b c) : injects E a c := by
  rcases hab with ⟨f, hgf, hrf, hif⟩
  rcases hbc with ⟨g, hgg, hrg, hig⟩
  let R : M → M → Prop := fun x z => ∃ y, val E f x y ∧ val E g y z
  have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
    have h1 : Definable E 3 (fun w => val E f (w 0) (w 2)) :=
      ((def_val.rel3 3 0 2).fixLast f).iff (fun w => by simp [Fin.snoc]; rfl)
    have h2 : Definable E 3 (fun w => val E g (w 2) (w 1)) :=
      ((def_val.rel3 3 2 1).fixLast g).iff (fun w => by simp [Fin.snoc]; rfl)
    exact (h1.and h2).ex.iff (fun v => by simp [R, Fin.snoc])
  obtain ⟨h, hgh, hvh⟩ := zf_repl_graph hZF R hR a (fun x hx => by
    obtain ⟨y, hy, _⟩ := hgf.1 x hx
    obtain ⟨z, hz, _⟩ := hgg.1 y (hrf x y hy)
    refine ⟨z, ⟨y, hy, hz⟩, ?_⟩
    rintro z' ⟨y', hy', hz'⟩
    have := graph_val_uniq hZF hgf hy' hy
    subst this
    exact graph_val_uniq hZF hgg hz' hz)
  refine ⟨h, hgh, ?_, ?_⟩
  · intro x z hxz
    obtain ⟨_, y, _, hyz⟩ := (hvh x z).mp hxz
    exact hrg y z hyz
  · intro x x' z h1 h2
    obtain ⟨_, y, hxy, hyz⟩ := (hvh x z).mp h1
    obtain ⟨_, y', hx'y', hy'z⟩ := (hvh x' z).mp h2
    have hy : y = y' := hig y y' z hyz hy'z
    subst hy
    exact hif x x' y hxy hx'y'

end BasicZF

section OrdinalsAndWO

variable {M : Type u} {E : M → M → Prop}

lemma E_irrefl (hZF : modelsZF E) (x : M) : ¬ E x x := by
  intro hxx
  obtain ⟨b, hb, hmin⟩ := zf_reg hZF (a := sng hZF x) ⟨x, (mem_sng hZF).mpr rfl⟩
  rw [mem_sng hZF] at hb; rw [hb] at hmin
  exact hmin x ((mem_sng hZF).mpr rfl) hxx

lemma E_asymm (hZF : modelsZF E) {x y : M} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨b, hb, hmin⟩ := zf_reg hZF (a := up hZF x y) ⟨x, (mem_up hZF).mpr (Or.inl rfl)⟩
  rw [mem_up hZF] at hb
  rcases hb with hb | hb
  · rw [hb] at hmin; exact hmin y ((mem_up hZF).mpr (Or.inr rfl)) hyx
  · rw [hb] at hmin; exact hmin x ((mem_up hZF).mpr (Or.inl rfl)) hxy

lemma ordinal_emp (hZF : modelsZF E) : ordinal E (emp hZF) :=
  ⟨fun _ h => (emp_spec hZF _ h).elim, fun _ _ _ h => (emp_spec hZF _ h).elim,
   fun _ _ h => (emp_spec hZF _ h).elim⟩

lemma ordinal_mem (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβα : E β α) :
    ordinal E β := by
  have hsub : sub E β α := hα.1 β hβα
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    have hxα := hsub x hx
    have hyα := hα.1 x hxα y hy
    rcases hα.2.2 y β hyα hβα with h | rfl | h
    · exact h
    · exfalso; exact E_irrefl hZF y (hα.2.1 y x y hyα hxα hyα hy hx)
    · exfalso; exact E_irrefl hZF β (hα.2.1 β y β hβα hyα hβα h (hα.2.1 y x β hyα hxα hβα hy hx))
  · intro x y z hx hy hz hxy hyz
    exact hα.2.1 x y z (hsub x hx) (hsub y hy) (hsub z hz) hxy hyz
  · intro x y hx hy
    exact hα.2.2 x y (hsub x hx) (hsub y hy)

lemma ordinal_suc (hZF : modelsZF E) {α : M} (hα : ordinal E α) : ordinal E (suc hZF α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    rw [mem_suc hZF] at hx ⊢
    rcases hx with hx | rfl
    · exact Or.inl (hα.1 x hx y hy)
    · exact Or.inl hy
  · intro x y z hx hy hz hxy hyz
    rw [mem_suc hZF] at hx hy hz
    rcases hz with hz | rfl
    · rcases hy with hy | rfl
      · rcases hx with hx | rfl
        · exact hα.2.1 x y z hx hy hz hxy hyz
        · exact (E_asymm hZF hxy hy).elim
      · exact (E_asymm hZF hz hyz).elim
    · rcases hy with hy | rfl
      · exact hα.1 y hy x hxy
      · exact hxy
  · intro x y hx hy
    rw [mem_suc hZF] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hα.2.2 x y hx hy
    · exact Or.inl hx
    · exact Or.inr (Or.inr hy)
    · exact Or.inr (Or.inl rfl)

lemma ordinal_sub_or_mem (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β)
    (hsub : sub E α β) (hne : α ≠ β) : E α β := by
  let P : M → Prop := fun x => ¬ E x α
  have hP : Definable E 1 (fun v => P (v 0)) := (Definable.const_mem_r 0 α).not
  obtain ⟨d, hd⟩ := zf_sep hZF P hP β
  have hdne : ∃ x, E x d := by
    by_contra h
    push Not at h
    apply hne
    refine zf_ext hZF (fun x => ⟨hsub x, fun hx => ?_⟩)
    by_contra hxα
    exact h x ((hd x).mpr ⟨hx, hxα⟩)
  obtain ⟨m, hm, hmin⟩ := zf_reg hZF hdne
  obtain ⟨hmβ, hmα⟩ := (hd m).mp hm
  have hmeq : m = α := by
    refine zf_ext hZF (fun x => ⟨?_, ?_⟩)
    · intro hxm
      have hxβ : E x β := hβ.1 m hmβ x hxm
      by_contra hxα
      exact hmin x ((hd x).mpr ⟨hxβ, hxα⟩) hxm
    · intro hxα
      have hxβ : E x β := hsub x hxα
      rcases hβ.2.2 x m hxβ hmβ with h | rfl | h
      · exact h
      · exact (hmα hxα).elim
      · exact (hmα (hα.1 x hxα m h)).elim
  rwa [← hmeq]

lemma ordinal_trichotomy (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β) :
    E α β ∨ α = β ∨ E β α := by
  let P : M → Prop := fun x => E x β
  have hP : Definable E 1 (fun v => P (v 0)) := Definable.const_mem_r 0 β
  obtain ⟨γ, hγ⟩ := zf_sep hZF P hP α
  have hγord : ordinal E γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨hxα, hxβ⟩ := (hγ x).mp hx
      exact (hγ y).mpr ⟨hα.1 x hxα y hy, hβ.1 x hxβ y hy⟩
    · intro x y z hx hy hz hxy hyz
      exact hα.2.1 x y z ((hγ x).mp hx).1 ((hγ y).mp hy).1 ((hγ z).mp hz).1 hxy hyz
    · intro x y hx hy
      exact hα.2.2 x y ((hγ x).mp hx).1 ((hγ y).mp hy).1
  have hγα : sub E γ α := fun x hx => ((hγ x).mp hx).1
  have hγβ : sub E γ β := fun x hx => ((hγ x).mp hx).2
  by_cases h1 : γ = α
  · subst h1
    by_cases h2 : γ = β
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (ordinal_sub_or_mem hZF hγord hβ hγβ h2)
  · by_cases h2 : γ = β
    · subst h2
      exact Or.inr (Or.inr (ordinal_sub_or_mem hZF hγord hα hγα h1))
    · exfalso
      have h3 := ordinal_sub_or_mem hZF hγord hα hγα h1
      have h4 := ordinal_sub_or_mem hZF hγord hβ hγβ h2
      exact E_irrefl hZF γ ((hγ γ).mpr ⟨h3, h4⟩)

lemma ordinal_sub_iff (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β) :
    sub E α β ↔ E α β ∨ α = β := by
  constructor
  · intro hsub
    by_cases h : α = β
    · exact Or.inr h
    · exact Or.inl (ordinal_sub_or_mem hZF hα hβ hsub h)
  · rintro (h | rfl)
    · exact hβ.1 α h
    · exact fun _ hx => hx

lemma ordinal_least (hZF : modelsZF E) {s : M} (hord : ∀ x, E x s → ordinal E x)
    (hne : ∃ x, E x s) : ∃! m, E m s ∧ ∀ x, E x s → m = x ∨ E m x := by
  obtain ⟨m, hm, hmin⟩ := zf_reg hZF hne
  refine ⟨m, ⟨hm, fun x hx => ?_⟩, ?_⟩
  · rcases ordinal_trichotomy hZF (hord m hm) (hord x hx) with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact (hmin x hx h).elim
  · rintro m' ⟨hm', hmin'⟩
    rcases hmin' m hm with rfl | h
    · rfl
    · exact (hmin m' hm' h).elim

lemma ordinal_least_pred (hZF : modelsZF E) (P : M → Prop)
    (hP : Definable E 1 (fun v => P (v 0)))
    (hex : ∃ α, ordinal E α ∧ P α) :
    ∃! m, ordinal E m ∧ P m ∧ ∀ β, ordinal E β → P β → m = β ∨ E m β := by
  rcases hex with ⟨α, hα, hPα⟩
  obtain ⟨s, hs⟩ := zf_sep hZF P hP (suc hZF α)
  have hsord : ∀ x, E x s → ordinal E x := fun x hx =>
    ordinal_mem hZF (ordinal_suc hZF hα) ((hs x).mp hx).1
  have hsne : ∃ x, E x s := ⟨α, (hs α).mpr ⟨(mem_suc hZF).mpr (Or.inr rfl), hPα⟩⟩
  obtain ⟨m, ⟨hms, hmin⟩, huniq⟩ := ordinal_least hZF hsord hsne
  obtain ⟨hmα, hPm⟩ := (hs m).mp hms
  have hmord : ordinal E m := ordinal_mem hZF (ordinal_suc hZF hα) hmα
  refine ⟨m, ⟨hmord, hPm, fun β hβ hPβ => ?_⟩, ?_⟩
  · rcases ordinal_trichotomy hZF hmord hβ with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · have hβs : E β s := (hs β).mpr ⟨(ordinal_suc hZF hα).1 m hmα β h, hPβ⟩
      rcases hmin β hβs with hmb | h'
      · rw [hmb] at h; exact (E_irrefl hZF β h).elim
      · exact (E_asymm hZF h h').elim
  · rintro m' ⟨hm'ord, hPm', hmin'⟩
    rcases hmin' m hmord hPm with rfl | h
    · rfl
    · have hm's : E m' s := (hs m').mpr ⟨(ordinal_suc hZF hα).1 m hmα m' h, hPm'⟩
      rcases hmin m' hm's with rfl | h'
      · exact (E_irrefl hZF m h).elim
      · exact (E_asymm hZF h h').elim

lemma ordinal_un (hZF : modelsZF E) {s : M} (hord : ∀ x, E x s → ordinal E x) :
    ordinal E (un hZF s) := by
  have helem : ∀ x, E x (un hZF s) → ordinal E x := by
    intro x hx
    obtain ⟨z, hzs, hxz⟩ := (mem_un hZF).mp hx
    exact ordinal_mem hZF (hord z hzs) hxz
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨z, hzs, hxz⟩ := (mem_un hZF).mp hx
    exact (mem_un hZF).mpr ⟨z, hzs, (hord z hzs).1 x hxz y hy⟩
  · intro x y z hx hy hz hxy hyz
    have hzord := helem z hz
    exact hzord.1 y hyz x hxy
  · intro x y hx hy
    exact ordinal_trichotomy hZF (helem x hx) (helem y hy)

lemma ordinal_bun (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β) :
    ordinal E (bun hZF α β) :=
  ordinal_un hZF (fun z hz => by rw [mem_up hZF] at hz; rcases hz with rfl | rfl <;> assumption)

lemma exists_omega (hZF : modelsZF E) :
    ∃ ω, ordinal E ω ∧ E (emp hZF) ω ∧ (∀ x, E x ω → E (suc hZF x) ω) ∧
      (∀ x, E x ω → x = emp hZF ∨ ∃ y, E y ω ∧ x = suc hZF y) := by
  obtain ⟨I, ⟨z, hzemp, hzI⟩, hIsuc⟩ := zf_exists_inf hZF
  have hz : z = emp hZF := zf_ext hZF (fun x => ⟨fun h => (hzemp x h).elim, fun h => (emp_spec hZF x h).elim⟩)
  subst hz
  let Ind : M → Prop := fun b => E (emp hZF) b ∧ ∀ x, E x b → E (suc hZF x) b
  have hInd : Definable E 1 (fun v => Ind (v 0)) := by
    have h1 : Definable E 1 (fun v => E (emp hZF) (v 0)) := Definable.const_mem_l (emp hZF) 0
    have h2 : Definable E 1 (fun v => ∀ x, E x (v 0) → ∃ y, successor E x y ∧ E y (v 0)) := by
      have inner : Definable E 3 (fun w => successor E (w 1) (w 2) ∧ E (w 2) (w 0)) :=
        (def_successor.rel2 1 2).and (Definable.mem 2 0)
      have h2' : Definable E 2 (fun w => E (w 1) (w 0) → ∃ y, successor E (w 1) y ∧ E y (w 0)) :=
        (Definable.mem 1 0).imp (inner.ex.iff (fun w => by simp [Fin.snoc]))
      exact h2'.all.iff (fun v => by simp [Fin.snoc])
    refine (h1.and h2).iff (fun v => ?_)
    refine and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ => ?_)))
    constructor
    · rintro ⟨y, hy, hyv⟩
      have : y = suc hZF x := zf_ext hZF (fun t => (hy t).trans (mem_suc hZF).symm)
      rwa [← this]
    · intro h
      exact ⟨suc hZF x, suc_successor hZF x, h⟩
  let P : M → Prop := fun x => ∀ b, E b (pow hZF I) → Ind b → E x b
  have hP : Definable E 1 (fun v => P (v 0)) := by
    have inner : Definable E 2 (fun w => E (w 1) (pow hZF I) → Ind (w 1) → E (w 0) (w 1)) :=
      (Definable.const_mem_r 1 (pow hZF I)).imp ((hInd.rel1 1).imp (Definable.mem 0 1))
    exact inner.all.iff (fun v => by simp [P, Fin.snoc])
  obtain ⟨ω, hω⟩ := zf_sep hZF P hP I
  have hIind : Ind I := ⟨hzI, fun x hx => by
    obtain ⟨y, hy, hyI⟩ := hIsuc x hx
    have : y = suc hZF x := zf_ext hZF (fun t => (hy t).trans (mem_suc hZF).symm)
    rwa [← this]⟩
  have hω_emp : E (emp hZF) ω := (hω _).mpr ⟨hzI, fun b _ hb => hb.1⟩
  have hω_suc : ∀ x, E x ω → E (suc hZF x) ω := by
    intro x hx
    obtain ⟨hxI, hxP⟩ := (hω x).mp hx
    exact (hω _).mpr ⟨hIind.2 x hxI, fun b hbI hb => hb.2 x (hxP b hbI hb)⟩
  have hω_min : ∀ s, sub E s ω → Ind s → s = ω := by
    intro s hs hsi
    have hsI : E s (pow hZF I) := (mem_pow hZF).mpr (fun x hx => ((hω x).mp (hs x hx)).1)
    exact zf_ext hZF (fun x => ⟨hs x, fun hx => ((hω x).mp hx).2 s hsI hsi⟩)
  -- Every element of ω is an ordinal
  have hω_ord_el : ∀ x, E x ω → ordinal E x := by
    obtain ⟨s, hs⟩ := zf_sep hZF (ordinal E) def_ordinal ω
    have hsi : Ind s := by
      refine ⟨(hs _).mpr ⟨hω_emp, ordinal_emp hZF⟩, fun x hx => ?_⟩
      obtain ⟨hxω, hxord⟩ := (hs x).mp hx
      exact (hs _).mpr ⟨hω_suc x hxω, ordinal_suc hZF hxord⟩
    have hseq : s = ω := hω_min s (fun x hx => ((hs x).mp hx).1) hsi
    intro x hx; rw [← hseq] at hx; exact ((hs x).mp hx).2
  -- ω is transitive
  have hω_trans : ∀ x, E x ω → sub E x ω := by
    let T : M → Prop := fun x => sub E x ω
    have hT : Definable E 1 (fun v => T (v 0)) :=
      ((def_sub.rel2 0 1).fixLast ω).iff (fun v => by simp [T, Fin.snoc])
    obtain ⟨s, hs⟩ := zf_sep hZF T hT ω
    have hsi : Ind s := by
      refine ⟨(hs _).mpr ⟨hω_emp, fun y hy => (emp_spec hZF y hy).elim⟩, fun x hx => ?_⟩
      obtain ⟨hxω, hxsub⟩ := (hs x).mp hx
      refine (hs _).mpr ⟨hω_suc x hxω, fun y hy => ?_⟩
      rw [mem_suc hZF] at hy
      rcases hy with hy | rfl
      · exact hxsub y hy
      · exact hxω
    have hseq : s = ω := hω_min s (fun x hx => ((hs x).mp hx).1) hsi
    intro x hx; rw [← hseq] at hx; exact ((hs x).mp hx).2
  have hω_ord : ordinal E ω :=
    ⟨hω_trans,
     fun x y z _ _ hz hxy hyz => (hω_ord_el z hz).1 y hyz x hxy,
     fun x y hx hy => ordinal_trichotomy hZF (hω_ord_el x hx) (hω_ord_el y hy)⟩
  -- Every element of ω is 0 or a successor
  have hω_cases : ∀ x, E x ω → x = emp hZF ∨ ∃ y, E y ω ∧ x = suc hZF y := by
    let Q : M → Prop := fun x => x = emp hZF ∨ ∃ y, E y ω ∧ successor E y x
    have hQ : Definable E 1 (fun v => Q (v 0)) := by
      have h1 : Definable E 1 (fun v => v 0 = emp hZF) := Definable.const_eq 0 (emp hZF)
      have h2 : Definable E 1 (fun v => ∃ y, E y ω ∧ successor E y (v 0)) :=
        ((Definable.const_mem_r 1 ω).and (def_successor.rel2 1 0)).ex.iff (fun v => by simp [Fin.snoc])
      exact h1.or h2
    obtain ⟨s, hs⟩ := zf_sep hZF Q hQ ω
    have hsi : Ind s := by
      refine ⟨(hs _).mpr ⟨hω_emp, Or.inl rfl⟩, fun x hx => ?_⟩
      obtain ⟨hxω, _⟩ := (hs x).mp hx
      exact (hs _).mpr ⟨hω_suc x hxω, Or.inr ⟨x, hxω, suc_successor hZF x⟩⟩
    have hseq : s = ω := hω_min s (fun x hx => ((hs x).mp hx).1) hsi
    intro x hx
    rw [← hseq] at hx
    rcases ((hs x).mp hx).2 with rfl | ⟨y, hyω, hys⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hyω, zf_ext hZF (fun t => (hys t).trans (mem_suc hZF).symm)⟩
  exact ⟨ω, hω_ord, hω_emp, hω_suc, hω_cases⟩

noncomputable def omega (hZF : modelsZF E) : M := (exists_omega hZF).choose
lemma ordinal_omega (hZF : modelsZF E) : ordinal E (omega hZF) := (exists_omega hZF).choose_spec.1
lemma emp_mem_omega (hZF : modelsZF E) : E (emp hZF) (omega hZF) := (exists_omega hZF).choose_spec.2.1
lemma suc_mem_omega (hZF : modelsZF E) {x : M} (hx : E x (omega hZF)) : E (suc hZF x) (omega hZF) :=
  (exists_omega hZF).choose_spec.2.2.1 x hx
lemma omega_cases (hZF : modelsZF E) {x : M} (hx : E x (omega hZF)) :
    x = emp hZF ∨ ∃ y, E y (omega hZF) ∧ x = suc hZF y :=
  (exists_omega hZF).choose_spec.2.2.2 x hx

-- Strict well-ordering on a set `a`
def isWO (E : M → M → Prop) (a r : M) : Prop :=
  (∀ t, E t r → ∃ x y, E x a ∧ E y a ∧ pair E x y t) ∧
  (∀ x, E x a → ¬ val E r x x) ∧
  (∀ x y z, E x a → E y a → E z a → val E r x y → val E r y z → val E r x z) ∧
  (∀ x y, E x a → E y a → val E r x y ∨ x = y ∨ val E r y x) ∧
  (∀ s, sub E s a → (∃ x, E x s) → ∃ m, E m s ∧ ∀ x, E x s → ¬ val E r x m)

lemma def_isWO : Definable E 2 (fun v => isWO E (v 0) (v 1)) := by
  have h1 : Definable E 2 (fun v => ∀ t, E t (v 1) → ∃ x, ∃ y, E x (v 0) ∧ E y (v 0) ∧ pair E x y t) := by
    have inner : Definable E 5 (fun u => E (u 3) (u 0) ∧ E (u 4) (u 0) ∧ pair E (u 3) (u 4) (u 2)) :=
      (Definable.mem 3 0).and ((Definable.mem 4 0).and (def_pair.rel3 3 4 2))
    exact ((Definable.mem 2 1).imp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
      (fun v => by simp [Fin.snoc])
  have h2 : Definable E 2 (fun v => ∀ x, E x (v 0) → ¬ val E (v 1) x x) :=
    ((Definable.mem 2 0).imp (def_val.rel3 1 2 2).not).all.iff (fun v => by simp [Fin.snoc])
  have h3 : Definable E 2 (fun v => ∀ x, ∀ y, ∀ z, E x (v 0) → E y (v 0) → E z (v 0) →
      val E (v 1) x y → val E (v 1) y z → val E (v 1) x z) := by
    have inner : Definable E 5 (fun u => E (u 2) (u 0) → E (u 3) (u 0) → E (u 4) (u 0) →
        val E (u 1) (u 2) (u 3) → val E (u 1) (u 3) (u 4) → val E (u 1) (u 2) (u 4)) :=
      (Definable.mem 2 0).imp ((Definable.mem 3 0).imp ((Definable.mem 4 0).imp
        ((def_val.rel3 1 2 3).imp ((def_val.rel3 1 3 4).imp (def_val.rel3 1 2 4)))))
    exact inner.all.all.all.iff (fun v => by simp [Fin.snoc])
  have h4 : Definable E 2 (fun v => ∀ x, ∀ y, E x (v 0) → E y (v 0) →
      val E (v 1) x y ∨ x = y ∨ val E (v 1) y x) := by
    have inner : Definable E 4 (fun u => E (u 2) (u 0) → E (u 3) (u 0) →
        val E (u 1) (u 2) (u 3) ∨ u 2 = u 3 ∨ val E (u 1) (u 3) (u 2)) :=
      (Definable.mem 2 0).imp ((Definable.mem 3 0).imp
        ((def_val.rel3 1 2 3).or ((Definable.eq 2 3).or (def_val.rel3 1 3 2))))
    exact inner.all.all.iff (fun v => by simp [Fin.snoc])
  have h5 : Definable E 2 (fun v => ∀ s, sub E s (v 0) → (∃ x, E x s) →
      ∃ m, E m s ∧ ∀ x, E x s → ¬ val E (v 1) x m) := by
    have hne : Definable E 3 (fun w => ∃ x, E x (w 2)) :=
      (Definable.mem 3 2).ex.iff (fun w => by simp [Fin.snoc]; rfl)
    have hmin : Definable E 4 (fun u => E (u 3) (u 2) ∧ ∀ x, E x (u 2) → ¬ val E (u 1) x (u 3)) :=
      (Definable.mem 3 2).and (((Definable.mem 4 2).imp (def_val.rel3 1 4 3).not).all.iff
        (fun u => by simp [Fin.snoc]; rfl))
    have inner : Definable E 3 (fun w => sub E (w 2) (w 0) → (∃ x, E x (w 2)) →
        ∃ m, E m (w 2) ∧ ∀ x, E x (w 2) → ¬ val E (w 1) x m) :=
      (def_sub.rel2 2 0).imp (hne.imp (hmin.ex.iff (fun w => by simp [Fin.snoc]; rfl)))
    exact inner.all.iff (fun v => by simp [Fin.snoc])
  exact (h1.and (h2.and (h3.and (h4.and h5)))).iff (fun v => by simp [isWO])

-- Order isomorphism from (a, r) to (α, E)
def isOrdIso (E : M → M → Prop) (a r α f : M) : Prop :=
  ordinal E α ∧ graph E f a ∧
  (∀ x y, val E f x y → E y α) ∧
  (∀ y, E y α → ∃ x, E x a ∧ val E f x y) ∧
  (∀ x₁ x₂ y₁ y₂, val E f x₁ y₁ → val E f x₂ y₂ → (val E r x₁ x₂ ↔ E y₁ y₂))

lemma def_isOrdIso : Definable E 4 (fun v => isOrdIso E (v 0) (v 1) (v 2) (v 3)) := by
  have h1 : Definable E 4 (fun v => ordinal E (v 2)) := def_ordinal.rel1 2
  have h2 : Definable E 4 (fun v => graph E (v 3) (v 0)) := def_graph.rel2 3 0
  have h3 : Definable E 4 (fun v => ∀ x, ∀ y, val E (v 3) x y → E y (v 2)) :=
    ((def_val.rel3 3 4 5).imp (Definable.mem 5 2)).all.all.iff (fun v => by simp [Fin.snoc]; rfl)
  have h4 : Definable E 4 (fun v => ∀ y, E y (v 2) → ∃ x, E x (v 0) ∧ val E (v 3) x y) := by
    have inner : Definable E 6 (fun u => E (u 5) (u 0) ∧ val E (u 3) (u 5) (u 4)) :=
      (Definable.mem 5 0).and (def_val.rel3 3 5 4)
    exact ((Definable.mem 4 2).imp (inner.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
      (fun v => by simp [Fin.snoc]; rfl)
  have h5 : Definable E 4 (fun v => ∀ x₁, ∀ x₂, ∀ y₁, ∀ y₂,
      val E (v 3) x₁ y₁ → val E (v 3) x₂ y₂ → (val E (v 1) x₁ x₂ ↔ E y₁ y₂)) := by
    have inner : Definable E 8 (fun u => val E (u 3) (u 4) (u 6) → val E (u 3) (u 5) (u 7) →
        (val E (u 1) (u 4) (u 5) ↔ E (u 6) (u 7))) :=
      (def_val.rel3 3 4 6).imp ((def_val.rel3 3 5 7).imp
        ((def_val.rel3 1 4 5).biimp (Definable.mem 6 7)))
    exact inner.all.all.all.all.iff (fun v => by simp [Fin.snoc]; rfl)
  exact (h1.and (h2.and (h3.and (h4.and h5)))).iff (fun v => by simp [isOrdIso])

lemma ordIso_uniq (hZF : modelsZF E) {a r α₁ f₁ α₂ f₂ : M}
    (hwo : isWO E a r) (hi1 : isOrdIso E a r α₁ f₁) (hi2 : isOrdIso E a r α₂ f₂) :
    α₁ = α₂ ∧ f₁ = f₂ := by
  let D : M → Prop := fun x => ∃ y₁, ∃ y₂, val E f₁ x y₁ ∧ val E f₂ x y₂ ∧ y₁ ≠ y₂
  have hD : Definable E 1 (fun v => D (v 0)) := by
    have h1 : Definable E 3 (fun w => val E f₁ (w 0) (w 1)) :=
      ((def_val.rel3 3 0 1).fixLast f₁).iff (fun w => by simp [Fin.snoc])
    have h2 : Definable E 3 (fun w => val E f₂ (w 0) (w 2)) :=
      ((def_val.rel3 3 0 2).fixLast f₂).iff (fun w => by simp [Fin.snoc]; rfl)
    exact (h1.and (h2.and (Definable.eq 1 2).not)).ex.ex.iff (fun v => by simp [D, Fin.snoc])
  obtain ⟨d, hd⟩ := zf_sep hZF D hD a
  have hd_emp : ∀ x, ¬ E x d := by
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 d (fun x hx => ((hd x).mp hx).1) hne
    obtain ⟨hma, y₁, y₂, h1, h2, hne12⟩ := (hd m).mp hm
    apply hne12
    refine zf_ext hZF (fun z => ⟨?_, ?_⟩)
    · intro hzy1
      have hzα1 : E z α₁ := hi1.1.1 y₁ (hi1.2.2.1 m y₁ h1) z hzy1
      obtain ⟨u, hua, huz⟩ := hi1.2.2.2.1 z hzα1
      have hrum : val E r u m := (hi1.2.2.2.2 u m z y₁ huz h1).mpr hzy1
      obtain ⟨z', hz', _⟩ := hi2.2.1.1 u hua
      have hzeq : z = z' := by
        by_contra hzz'
        exact hmin u ((hd u).mpr ⟨hua, z, z', huz, hz', hzz'⟩) hrum
      subst hzeq
      exact (hi2.2.2.2.2 u m z y₂ hz' h2).mp hrum
    · intro hzy2
      have hzα2 : E z α₂ := hi2.1.1 y₂ (hi2.2.2.1 m y₂ h2) z hzy2
      obtain ⟨u, hua, huz⟩ := hi2.2.2.2.1 z hzα2
      have hrum : val E r u m := (hi2.2.2.2.2 u m z y₂ huz h2).mpr hzy2
      obtain ⟨z', hz', _⟩ := hi1.2.1.1 u hua
      have hzeq : z' = z := by
        by_contra hzz'
        exact hmin u ((hd u).mpr ⟨hua, z', z, hz', huz, hzz'⟩) hrum
      subst hzeq
      exact (hi1.2.2.2.2 u m z' y₁ hz' h1).mp hrum
  have hfeq : f₁ = f₂ := by
    refine graph_ext hZF hi1.2.1 hi2.2.1 (fun x y => ⟨?_, ?_⟩)
    · intro h1
      have hxa := graph_val_dom hZF hi1.2.1 h1
      obtain ⟨y', h2, _⟩ := hi2.2.1.1 x hxa
      have : y = y' := by
        by_contra hne; exact hd_emp x ((hd x).mpr ⟨hxa, y, y', h1, h2, hne⟩)
      rwa [this]
    · intro h2
      have hxa := graph_val_dom hZF hi2.2.1 h2
      obtain ⟨y', h1, _⟩ := hi1.2.1.1 x hxa
      have : y' = y := by
        by_contra hne; exact hd_emp x ((hd x).mpr ⟨hxa, y', y, h1, h2, hne⟩)
      rwa [← this]
  subst hfeq
  refine ⟨zf_ext hZF (fun y => ⟨?_, ?_⟩), rfl⟩
  · intro hy1
    obtain ⟨x, _, hxy⟩ := hi1.2.2.2.1 y hy1
    exact hi2.2.2.1 x y hxy
  · intro hy2
    obtain ⟨x, _, hxy⟩ := hi2.2.2.2.1 y hy2
    exact hi1.2.2.1 x y hxy

lemma isWO_sub (hZF : modelsZF E) {a r s : M} (hwo : isWO E a r) (hsub : sub E s a) :
    ∃ r', isWO E s r' ∧ ∀ x y, E x s → E y s → (val E r' x y ↔ val E r x y) := by
  let P : M → Prop := fun t => ∃ x, ∃ y, E x s ∧ E y s ∧ pair E x y t
  have hP : Definable E 1 (fun v => P (v 0)) :=
    ((Definable.const_mem_r 1 s).and ((Definable.const_mem_r 2 s).and (def_pair.rel3 1 2 0))).ex.ex.iff
      (fun v => by simp [P, Fin.snoc])
  obtain ⟨r', hr'⟩ := zf_sep hZF P hP r
  have hval : ∀ x y, E x s → E y s → (val E r' x y ↔ val E r x y) := by
    intro x y hx hy
    rw [val_iff hZF, val_iff hZF, hr']
    exact ⟨fun h => h.1, fun h => ⟨h, x, y, hx, hy, pr_pair hZF x y⟩⟩
  refine ⟨r', ⟨?_, ?_, ?_, ?_, ?_⟩, hval⟩
  · intro t ht; exact ((hr' t).mp ht).2
  · intro x hx hxx; exact hwo.2.1 x (hsub x hx) ((hval x x hx hx).mp hxx)
  · intro x y z hx hy hz hxy hyz
    exact (hval x z hx hz).mpr (hwo.2.2.1 x y z (hsub x hx) (hsub y hy) (hsub z hz)
      ((hval x y hx hy).mp hxy) ((hval y z hy hz).mp hyz))
  · intro x y hx hy
    rcases hwo.2.2.2.1 x y (hsub x hx) (hsub y hy) with h | h | h
    · exact Or.inl ((hval x y hx hy).mpr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hval y x hy hx).mpr h))
  · intro t ht hne
    obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 t (fun x hx => hsub x (ht x hx)) hne
    exact ⟨m, hm, fun x hx hxm => hmin x hx ((hval x m (ht x hx) (ht m hm)).mp hxm)⟩

lemma wo_iso_ordinal (hZF : modelsZF E) {a r : M} (hwo : isWO E a r) :
    ∃! α, ∃ f, isOrdIso E a r α f := by
  -- Helper: initial segment of a below x
  let InitSeg : M → M → Prop := fun x s => ∀ y, E y s ↔ E y a ∧ val E r y x
  have hInitSeg : Definable E 2 (fun v => InitSeg (v 0) (v 1)) := by
    have hval : Definable E 3 (fun w => val E r (w 2) (w 0)) :=
      ((def_val.rel3 3 2 0).fixLast r).iff (fun w => by simp [Fin.snoc]; rfl)
    have inner : Definable E 3 (fun w => E (w 2) (w 1) ↔ E (w 2) a ∧ val E r (w 2) (w 0)) :=
      (Definable.mem 2 1).biimp ((Definable.const_mem_r 2 a).and hval)
    exact inner.all.iff (fun v => by simp [InitSeg, Fin.snoc])
  -- R x β: β is the order-type of (initSeg x, r)
  let R : M → M → Prop := fun x β => ∃ s, ∃ f, InitSeg x s ∧ isOrdIso E s r β f
  have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
    have hiso : Definable E 4 (fun w => isOrdIso E (w 2) r (w 1) (w 3)) :=
      ((def_isOrdIso.rel4 2 4 1 3).fixLast r).iff (fun w => by simp [Fin.snoc]; rfl)
    exact ((hInitSeg.rel2 0 2).and hiso).ex.ex.iff (fun v => by simp [R, Fin.snoc])
  -- Helper: given a downward-closed subset `u ⊆ a` where every `x ∈ u` has a unique β with R x β,
  -- we get an ordinal β₀ and an isomorphism f₀ from (u, r) to (β₀, E).
  have build_iso : ∀ u, sub E u a →
      (∀ x y, E x u → E y a → val E r y x → E y u) →
      (∀ x, E x u → ∃ β, R x β) →
      ∃ β₀ f₀, isOrdIso E u r β₀ f₀ := by
    intro u hu hdown hgood
    have hRuniq : ∀ x, E x u → ∃! β, R x β := by
      intro x hxu
      obtain ⟨β, s, f, hs, hf⟩ := hgood x hxu
      refine ⟨β, ⟨s, f, hs, hf⟩, ?_⟩
      rintro β' ⟨s', f', hs', hf'⟩
      have hss' : s = s' := zf_ext hZF (fun y => (hs y).trans (hs' y).symm)
      subst hss'
      obtain ⟨r', hwo', hr'⟩ := isWO_sub hZF hwo (fun y hy => ((hs y).mp hy).1)
      have hf1 : isOrdIso E s r' β f :=
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun x₁ x₂ y₁ y₂ h1 h2 =>
          (hr' x₁ x₂ (graph_val_dom hZF hf.2.1 h1) (graph_val_dom hZF hf.2.1 h2)).trans
            (hf.2.2.2.2 x₁ x₂ y₁ y₂ h1 h2)⟩
      have hf2 : isOrdIso E s r' β' f' :=
        ⟨hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, fun x₁ x₂ y₁ y₂ h1 h2 =>
          (hr' x₁ x₂ (graph_val_dom hZF hf'.2.1 h1) (graph_val_dom hZF hf'.2.1 h2)).trans
            (hf'.2.2.2.2 x₁ x₂ y₁ y₂ h1 h2)⟩
      exact (ordIso_uniq hZF hwo' hf2 hf1).1
    obtain ⟨f₀, hgf₀, hvf₀⟩ := zf_repl_graph hZF R hR u hRuniq
    obtain ⟨β₀, hβ₀⟩ := zf_repl hZF R hR u hRuniq
    -- Key compatibility: if x₁, x₂ ∈ u with r x₁ x₂, and f₀(x₂) = β₂ witnessed by (s₂, g₂),
    -- then g₂(x₁) = f₀(x₁) ∈ β₂!
    have hcompat : ∀ x₁ x₂ β₁ β₂ s₂ g₂, E x₁ u → E x₂ u → val E r x₁ x₂ →
        R x₁ β₁ → InitSeg x₂ s₂ → isOrdIso E s₂ r β₂ g₂ →
        val E g₂ x₁ β₁ ∧ E β₁ β₂ := by
      intro x₁ x₂ β₁ β₂ s₂ g₂ hx1 hx2 hr12 hR1 hs2 hg2
      have hx1s2 : E x₁ s₂ := (hs2 x₁).mpr ⟨hu x₁ hx1, hr12⟩
      obtain ⟨γ, hg2x1, _⟩ := hg2.2.1.1 x₁ hx1s2
      have hγβ2 : E γ β₂ := hg2.2.2.1 x₁ γ hg2x1
      -- Restrict g₂ to initSeg x₁ to show R x₁ γ
      obtain ⟨s₁, hs₁⟩ := zf_sep hZF (fun y => val E r y x₁)
        (((def_val.rel3 1 0 2).fixLast x₁).fixLast r |>.iff (fun v => by simp [Fin.snoc])) a
      have hs1_init : InitSeg x₁ s₁ := fun y => hs₁ y
      have hs1_sub : sub E s₁ s₂ := fun y hy => by
        obtain ⟨hya, hry1⟩ := (hs₁ y).mp hy
        exact (hs2 y).mpr ⟨hya, hwo.2.2.1 y x₁ x₂ hya (hu x₁ hx1) (hu x₂ hx2) hry1 hr12⟩
      let Rg : M → M → Prop := fun y z => val E g₂ y z
      have hRg : Definable E 2 (fun v => Rg (v 0) (v 1)) :=
        ((def_val.rel3 2 0 1).fixLast g₂).iff (fun v => by simp [Rg, Fin.snoc])
      obtain ⟨g₁, hgg₁, hvg₁⟩ := zf_repl_graph hZF Rg hRg s₁ (fun y hy => hg2.2.1.1 y (hs1_sub y hy))
      have hg1_iso : isOrdIso E s₁ r γ g₁ := by
        refine ⟨ordinal_mem hZF hg2.1 hγβ2, hgg₁, ?_, ?_, ?_⟩
        · intro y z hyz
          obtain ⟨hys1, hg2yz⟩ := (hvg₁ y z).mp hyz
          have hry1 : val E r y x₁ := ((hs₁ y).mp hys1).2
          exact (hg2.2.2.2.2 y x₁ z γ hg2yz hg2x1).mp hry1
        · intro z hzγ
          have hzβ2 : E z β₂ := hg2.1.1 γ hγβ2 z hzγ
          obtain ⟨y, hys2, hg2yz⟩ := hg2.2.2.2.1 z hzβ2
          have hry1 : val E r y x₁ := (hg2.2.2.2.2 y x₁ z γ hg2yz hg2x1).mpr hzγ
          have hys1 : E y s₁ := (hs₁ y).mpr ⟨((hs2 y).mp hys2).1, hry1⟩
          exact ⟨y, hys1, (hvg₁ y z).mpr ⟨hys1, hg2yz⟩⟩
        · intro y₁ y₂ z₁ z₂ h1 h2
          exact hg2.2.2.2.2 y₁ y₂ z₁ z₂ ((hvg₁ y₁ z₁).mp h1).2 ((hvg₁ y₂ z₂).mp h2).2
      have hR1γ : R x₁ γ := ⟨s₁, g₁, hs1_init, hg1_iso⟩
      have hβ1eq : β₁ = γ := by
        obtain ⟨β, _, huniq⟩ := hRuniq x₁ hx1
        exact (huniq β₁ hR1).trans (huniq γ hR1γ).symm
      subst hβ1eq
      exact ⟨hg2x1, hγβ2⟩
    have hβ0_el_ord : ∀ y, E y β₀ → ordinal E y := by
      intro y hy
      obtain ⟨x, _, _, _, _, hf⟩ := (hβ₀ y).mp hy
      exact hf.1
    have hβ0_trans : ∀ y, E y β₀ → sub E y β₀ := by
      intro y hy z hz
      obtain ⟨x, hxu, s, g, hs, hg⟩ := (hβ₀ y).mp hy
      obtain ⟨x', hx's, hgxz⟩ := hg.2.2.2.1 z hz
      obtain ⟨hx'a, hrx'x⟩ := (hs x').mp hx's
      have hx'u : E x' u := hdown x x' hxu hx'a hrx'x
      obtain ⟨β', hR'⟩ := hgood x' hx'u
      have ⟨hgx'β', _⟩ := hcompat x' x β' y s g hx'u hxu hrx'x hR' hs hg
      have hzeq : z = β' := graph_val_uniq hZF hg.2.1 hgxz hgx'β'
      subst hzeq
      exact (hβ₀ z).mpr ⟨x', hx'u, hR'⟩
    have hβ0_ord : ordinal E β₀ :=
      ⟨hβ0_trans,
       fun x y z _ _ hz hxy hyz => (hβ0_el_ord z hz).1 y hyz x hxy,
       fun x y hx hy => ordinal_trichotomy hZF (hβ0_el_ord x hx) (hβ0_el_ord y hy)⟩
    refine ⟨β₀, f₀, hβ0_ord, hgf₀, ?_, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨hxu, hRx⟩ := (hvf₀ x y).mp hxy
      exact (hβ₀ y).mpr ⟨x, hxu, hRx⟩
    · intro y hy
      obtain ⟨x, hxu, hRx⟩ := (hβ₀ y).mp hy
      exact ⟨x, hxu, (hvf₀ x y).mpr ⟨hxu, hRx⟩⟩
    · intro x₁ x₂ y₁ y₂ h1 h2
      obtain ⟨hx1, hR1⟩ := (hvf₀ x₁ y₁).mp h1
      obtain ⟨hx2, hR2⟩ := (hvf₀ x₂ y₂).mp h2
      constructor
      · intro hr12
        rcases hR2 with ⟨s₂, g₂, hs₂, hg₂⟩
        exact (hcompat x₁ x₂ y₁ y₂ s₂ g₂ hx1 hx2 hr12 hR1 hs₂ hg₂).2
      · intro hy12
        rcases hwo.2.2.2.1 x₁ x₂ (hu x₁ hx1) (hu x₂ hx2) with h | rfl | h
        · exact h
        · exfalso
          have : y₁ = y₂ := graph_val_uniq hZF hgf₀ h1 h2
          subst this; exact E_irrefl hZF y₁ hy12
        · exfalso
          rcases hR1 with ⟨s₁, g₁, hs₁, hg₁⟩
          have hy21 := (hcompat x₂ x₁ y₂ y₁ s₁ g₁ hx2 hx1 h hR2 hs₁ hg₁).2
          exact E_asymm hZF hy12 hy21
  -- Show every x ∈ a satisfies ∃ β, R x β
  have hall : ∀ x, E x a → ∃ β, R x β := by
    let Bad : M → Prop := fun x => ¬ ∃ β, R x β
    have hBad : Definable E 1 (fun v => Bad (v 0)) := (hR.ex.iff (fun v => by simp [Fin.snoc])).not
    obtain ⟨bad, hbad⟩ := zf_sep hZF Bad hBad a
    by_contra h
    push Not at h
    obtain ⟨x, hxa, hxbad⟩ := h
    obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 bad (fun y hy => ((hbad y).mp hy).1) ⟨x, (hbad x).mpr ⟨hxa, fun ⟨β, hβ⟩ => hxbad β hβ⟩⟩
    obtain ⟨hma, hmbad⟩ := (hbad m).mp hm
    obtain ⟨s, hs⟩ := zf_sep hZF (fun y => val E r y m)
      (((def_val.rel3 1 0 2).fixLast m).fixLast r |>.iff (fun v => by simp [Fin.snoc])) a
    have hgood_s : ∀ y, E y s → ∃ β, R y β := by
      intro y hy
      obtain ⟨hya, hrym⟩ := (hs y).mp hy
      by_contra hybad
      exact hmin y ((hbad y).mpr ⟨hya, hybad⟩) hrym
    obtain ⟨β₀, f₀, hiso⟩ := build_iso s (fun y hy => ((hs y).mp hy).1)
      (fun x y hx hy hrx => (hs y).mpr ⟨hy, hwo.2.2.1 y x m hy ((hs x).mp hx).1 hma hrx ((hs x).mp hx).2⟩)
      hgood_s
    exact hmbad ⟨β₀, s, f₀, fun y => hs y, hiso⟩
  obtain ⟨α, f, hiso⟩ := build_iso a (fun _ hx => hx) (fun _ _ _ hy _ => hy) hall
  exact ⟨α, ⟨f, hiso⟩, fun α' ⟨f', hiso'⟩ => (ordIso_uniq hZF hwo hiso' hiso).1⟩

lemma exists_hartogs (hZF : modelsZF E) (a : M) :
    ∃ H, ordinal E H ∧ (∀ β, E β H ↔ ordinal E β ∧ injects E β a) := by
  let Wpred : M → Prop := fun p => ∃ s, ∃ r, pair E s r p ∧ isWO E s r
  have hWpred : Definable E 1 (fun v => Wpred (v 0)) :=
    ((def_pair.rel3 1 2 0).and (def_isWO.rel2 1 2)).ex.ex.iff (fun v => by simp [Wpred, Fin.snoc])
  obtain ⟨W, hW⟩ := zf_sep hZF Wpred hWpred (cart hZF (pow hZF a) (pow hZF (cart hZF a a)))
  let Otp : M → M → Prop := fun p β => ∃ s, ∃ r, pair E s r p ∧ ∃ f, isOrdIso E s r β f
  have hOtp : Definable E 2 (fun v => Otp (v 0) (v 1)) := by
    have inner : Definable E 4 (fun w => pair E (w 2) (w 3) (w 0) ∧ ∃ f, isOrdIso E (w 2) (w 3) (w 1) f) :=
      (def_pair.rel3 2 3 0).and ((def_isOrdIso.rel4 2 3 1 4).ex.iff (fun w => by simp [Fin.snoc]; rfl))
    exact inner.ex.ex.iff (fun v => by simp [Otp, Fin.snoc])
  have hOtp_fun : ∀ p, E p W → ∃! β, Otp p β := by
    intro p hp
    obtain ⟨_, s, r, hp_sr, hwo⟩ := (hW p).mp hp
    obtain ⟨β, ⟨f, hf⟩, huniq⟩ := wo_iso_ordinal hZF hwo
    refine ⟨β, ⟨s, r, hp_sr, f, hf⟩, ?_⟩
    rintro β' ⟨s', r', hp_sr', f', hf'⟩
    have heq : pr hZF s r = pr hZF s' r' := (pair_eq hZF hp_sr).symm.trans (pair_eq hZF hp_sr')
    obtain ⟨rfl, rfl⟩ := pair_inj hZF heq
    exact huniq β' ⟨f', hf'⟩
  obtain ⟨H, hH⟩ := zf_repl hZF Otp hOtp W hOtp_fun
  have hH_iff : ∀ β, E β H ↔ ordinal E β ∧ injects E β a := by
    intro β
    rw [hH]
    constructor
    · rintro ⟨p, hpW, s, r, hp_sr, f, hf⟩
      obtain ⟨hp_cart, s', r', hp_sr', hwo⟩ := (hW p).mp hpW
      have heq : pr hZF s r = pr hZF s' r' := (pair_eq hZF hp_sr).symm.trans (pair_eq hZF hp_sr')
      obtain ⟨rfl, rfl⟩ := pair_inj hZF heq
      obtain ⟨s'', r'', hs'', _, hp_cart_eq⟩ := (mem_cart hZF).mp hp_cart
      obtain ⟨rfl, rfl⟩ := pair_inj hZF ((pair_eq hZF hp_sr).symm.trans hp_cart_eq)
      have hsub : sub E s a := (mem_pow hZF).mp hs''
      -- Invert f to get an injection β → s ⊆ a
      let Finv : M → M → Prop := fun y x => val E f x y
      have hFinv : Definable E 2 (fun v => Finv (v 0) (v 1)) :=
        ((def_val.rel3 2 1 0).fixLast f).iff (fun v => by simp [Finv, Fin.snoc])
      have hf_inj : ∀ x₁ x₂ y, val E f x₁ y → val E f x₂ y → x₁ = x₂ := by
        intro x₁ x₂ y h1 h2
        have hx1 := graph_val_dom hZF hf.2.1 h1
        have hx2 := graph_val_dom hZF hf.2.1 h2
        rcases hwo.2.2.2.1 x₁ x₂ hx1 hx2 with h | h | h
        · exact (E_irrefl hZF y ((hf.2.2.2.2 x₁ x₂ y y h1 h2).mp h)).elim
        · exact h
        · exact (E_irrefl hZF y ((hf.2.2.2.2 x₂ x₁ y y h2 h1).mp h)).elim
      obtain ⟨g, hgg, hvg⟩ := zf_repl_graph hZF Finv hFinv β (fun y hy => by
        obtain ⟨x, _, hxy⟩ := hf.2.2.2.1 y hy
        exact ⟨x, hxy, fun x' hx'y => hf_inj x' x y hx'y hxy⟩)
      refine ⟨hf.1, g, hgg, ?_, ?_⟩
      · intro y x hyx
        exact hsub x (graph_val_dom hZF hf.2.1 ((hvg y x).mp hyx).2)
      · intro y y' x h1 h2
        exact graph_val_uniq hZF hf.2.1 ((hvg y x).mp h1).2 ((hvg y' x).mp h2).2
    · rintro ⟨hβord, g, hgg, hrg, hig⟩
      -- Image s = g[β] ⊆ a, and pushforward well-order r on s
      obtain ⟨s, hs⟩ := zf_sep hZF (fun x => ∃ y, E y β ∧ val E g y x)
        (((Definable.const_mem_r 1 β).and (show Definable E 2 (fun w => val E g (w 1) (w 0)) from
          ((def_val.rel3 2 1 0).fixLast g).iff (fun w => by simp [Fin.snoc]))).ex.iff (fun v => by simp [Fin.snoc])) a
      obtain ⟨r, hr⟩ := zf_sep hZF (fun t => ∃ x₁, ∃ x₂, pair E x₁ x₂ t ∧
          ∃ y₁, ∃ y₂, E y₁ β ∧ E y₂ β ∧ val E g y₁ x₁ ∧ val E g y₂ x₂ ∧ E y₁ y₂)
        (by
          have h1 : Definable E 5 (fun u => E (u 3) β ∧ E (u 4) β ∧ val E g (u 3) (u 1) ∧ val E g (u 4) (u 2) ∧ E (u 3) (u 4)) :=
            (Definable.const_mem_r 3 β).and ((Definable.const_mem_r 4 β).and
              ((((def_val.rel3 5 3 1).fixLast g).iff (fun u => by simp [Fin.snoc]; rfl)).and
               ((((def_val.rel3 5 4 2).fixLast g).iff (fun u => by simp [Fin.snoc]; rfl)).and
                (Definable.mem 3 4))))
          have inner : Definable E 3 (fun w => pair E (w 1) (w 2) (w 0) ∧
              ∃ y₁, ∃ y₂, E y₁ β ∧ E y₂ β ∧ val E g y₁ (w 1) ∧ val E g y₂ (w 2) ∧ E y₁ y₂) :=
            (def_pair.rel3 1 2 0).and (h1.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))
          exact inner.ex.ex.iff (fun v => by simp [Fin.snoc])) (cart hZF s s)
      have hr_val : ∀ x₁ x₂, val E r x₁ x₂ ↔
          ∃ y₁ y₂, E y₁ β ∧ E y₂ β ∧ val E g y₁ x₁ ∧ val E g y₂ x₂ ∧ E y₁ y₂ := by
        intro x₁ x₂
        rw [val_iff hZF, hr]
        constructor
        · rintro ⟨_, x₁', x₂', hp, h⟩
          obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
          exact h
        · rintro ⟨y₁, y₂, hy1, hy2, h1, h2, h12⟩
          exact ⟨pr_mem_cart hZF ((hs x₁).mpr ⟨hrg y₁ x₁ h1, y₁, hy1, h1⟩)
                  ((hs x₂).mpr ⟨hrg y₂ x₂ h2, y₂, hy2, h2⟩),
                 x₁, x₂, pr_pair hZF x₁ x₂, y₁, y₂, hy1, hy2, h1, h2, h12⟩
      have hwo : isWO E s r := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          obtain ⟨x₁, x₂, hx1, hx2, rfl⟩ := (mem_cart hZF).mp ((hr t).mp ht).1
          exact ⟨x₁, x₂, hx1, hx2, pr_pair hZF x₁ x₂⟩
        · intro x _ hxx
          obtain ⟨y₁, y₂, _, _, h1, h2, h12⟩ := (hr_val x x).mp hxx
          have := hig y₁ y₂ x h1 h2; subst this
          exact E_irrefl hZF y₁ h12
        · intro x₁ x₂ x₃ _ _ _ h12 h23
          obtain ⟨y₁, y₂, hy1, hy2, hg1, hg2, hy12⟩ := (hr_val x₁ x₂).mp h12
          obtain ⟨y₂', y₃, _, hy3, hg2', hg3, hy23⟩ := (hr_val x₂ x₃).mp h23
          have := hig y₂ y₂' x₂ hg2 hg2'; subst this
          exact (hr_val x₁ x₃).mpr ⟨y₁, y₃, hy1, hy3, hg1, hg3, hβord.2.1 y₁ y₂ y₃ hy1 hy2 hy3 hy12 hy23⟩
        · intro x₁ x₂ hx1 hx2
          obtain ⟨_, y₁, hy1, hg1⟩ := (hs x₁).mp hx1
          obtain ⟨_, y₂, hy2, hg2⟩ := (hs x₂).mp hx2
          rcases hβord.2.2 y₁ y₂ hy1 hy2 with h | rfl | h
          · exact Or.inl ((hr_val x₁ x₂).mpr ⟨y₁, y₂, hy1, hy2, hg1, hg2, h⟩)
          · exact Or.inr (Or.inl (graph_val_uniq hZF hgg hg1 hg2))
          · exact Or.inr (Or.inr ((hr_val x₂ x₁).mpr ⟨y₂, y₁, hy2, hy1, hg2, hg1, h⟩))
        · intro u hus hune
          -- Pull u back to β and take ordinal least element
          obtain ⟨v, hv⟩ := zf_sep hZF (fun y => ∃ x, E x u ∧ val E g y x)
            (((Definable.const_mem_r 1 u).and (((def_val.rel3 2 0 1).fixLast g).iff
              (fun w => by simp [Fin.snoc]; rfl))).ex.iff (fun w => by simp [Fin.snoc])) β
          obtain ⟨x₀, hx0u⟩ := hune
          obtain ⟨_, y₀, hy0β, hg0⟩ := (hs x₀).mp (hus x₀ hx0u)
          have hvne : ∃ y, E y v := ⟨y₀, (hv y₀).mpr ⟨hy0β, x₀, hx0u, hg0⟩⟩
          have hvord : ∀ y, E y v → ordinal E y := fun y hy => ordinal_mem hZF hβord ((hv y).mp hy).1
          obtain ⟨mβ, ⟨hmv, hmin⟩, _⟩ := ordinal_least hZF hvord hvne
          obtain ⟨hmβ', m, hmu, hgm⟩ := (hv mβ).mp hmv
          refine ⟨m, hmu, fun x hxu hrxm => ?_⟩
          obtain ⟨y₁, y₂, hy1, _, hg1, hg2, hy12⟩ := (hr_val x m).mp hrxm
          have := hig y₂ mβ m hg2 hgm; subst this
          have hy1v : E y₁ v := (hv y₁).mpr ⟨hy1, x, hxu, hg1⟩
          rcases hmin y₁ hy1v with hmy | h'
          · rw [hmy] at hy12; exact E_irrefl hZF y₁ hy12
          · exact E_asymm hZF hy12 h'
      -- Inverse of g on s is an order-iso from (s, r) to (β, E)
      let Ginv : M → M → Prop := fun x y => E y β ∧ val E g y x
      have hGinv : Definable E 2 (fun v => Ginv (v 0) (v 1)) :=
        (Definable.const_mem_r 1 β).and (show Definable E 2 (fun v => val E g (v 1) (v 0)) from
          ((def_val.rel3 2 1 0).fixLast g).iff (fun v => by simp [Fin.snoc]))
      obtain ⟨f, hgf, hvf⟩ := zf_repl_graph hZF Ginv hGinv s (fun x hx => by
        obtain ⟨_, y, hy, hgyx⟩ := (hs x).mp hx
        exact ⟨y, ⟨hy, hgyx⟩, fun y' ⟨_, hgy'x⟩ => hig y' y x hgy'x hgyx⟩)
      have hiso : isOrdIso E s r β f := by
        refine ⟨hβord, hgf, ?_, ?_, ?_⟩
        · intro x y hxy; exact ((hvf x y).mp hxy).2.1
        · intro y hy
          obtain ⟨x, hgyx, _⟩ := hgg.1 y hy
          have hxs : E x s := (hs x).mpr ⟨hrg y x hgyx, y, hy, hgyx⟩
          exact ⟨x, hxs, (hvf x y).mpr ⟨hxs, hy, hgyx⟩⟩
        · intro x₁ x₂ y₁ y₂ h1 h2
          obtain ⟨_, hy1, hg1⟩ := (hvf x₁ y₁).mp h1
          obtain ⟨_, hy2, hg2⟩ := (hvf x₂ y₂).mp h2
          rw [hr_val]
          constructor
          · rintro ⟨y₁', y₂', _, _, hg1', hg2', h12⟩
            have e1 := hig y₁ y₁' x₁ hg1 hg1'
            have e2 := hig y₂ y₂' x₂ hg2 hg2'
            subst e1; subst e2; exact h12
          · intro h12; exact ⟨y₁, y₂, hy1, hy2, hg1, hg2, h12⟩
      have hpW : E (pr hZF s r) W := by
        refine (hW _).mpr ⟨pr_mem_cart hZF ((mem_pow hZF).mpr (fun x hx => ((hs x).mp hx).1))
          ((mem_pow hZF).mpr (fun t ht => by
            obtain ⟨x₁, x₂, hx1, hx2, rfl⟩ := (mem_cart hZF).mp ((hr t).mp ht).1
            exact pr_mem_cart hZF ((hs x₁).mp hx1).1 ((hs x₂).mp hx2).1)),
          s, r, pr_pair hZF s r, hwo⟩
      exact ⟨pr hZF s r, hpW, s, r, pr_pair hZF s r, f, hiso⟩
  have hH_ord : ordinal E H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨hxord, hxinj⟩ := (hH_iff x).mp hx
      exact (hH_iff y).mpr ⟨ordinal_mem hZF hxord hy,
        injects_trans hZF (injects_of_sub hZF (hxord.1 y hy)) hxinj⟩
    · intro x y z _ _ hz hxy hyz
      exact ((hH_iff z).mp hz).1.1 y hyz x hxy
    · intro x y hx hy
      exact ordinal_trichotomy hZF ((hH_iff x).mp hx).1 ((hH_iff y).mp hy).1
  exact ⟨H, hH_ord, hH_iff⟩

noncomputable def hartogs (hZF : modelsZF E) (a : M) : M := (exists_hartogs hZF a).choose
lemma ordinal_hartogs (hZF : modelsZF E) (a : M) : ordinal E (hartogs hZF a) :=
  (exists_hartogs hZF a).choose_spec.1
lemma mem_hartogs (hZF : modelsZF E) {a β : M} :
    E β (hartogs hZF a) ↔ ordinal E β ∧ injects E β a :=
  (exists_hartogs hZF a).choose_spec.2 β
lemma not_injects_hartogs (hZF : modelsZF E) (a : M) : ¬ injects E (hartogs hZF a) a := by
  intro hinj
  exact E_irrefl hZF (hartogs hZF a) ((mem_hartogs hZF).mpr ⟨ordinal_hartogs hZF a, hinj⟩)

def isInitial (E : M → M → Prop) (κ : M) : Prop :=
  ordinal E κ ∧ ∀ β, E β κ → ¬ injects E κ β

lemma isInitial_hartogs (hZF : modelsZF E) (a : M) : isInitial E (hartogs hZF a) := by
  refine ⟨ordinal_hartogs hZF a, fun β hβ hinj => ?_⟩
  have hβa : injects E β a := ((mem_hartogs hZF).mp hβ).2
  exact not_injects_hartogs hZF a (injects_trans hZF hinj hβa)

lemma isInitial_un (hZF : modelsZF E) {s : M} (hs : ∀ κ, E κ s → isInitial E κ) :
    isInitial E (un hZF s) := by
  refine ⟨ordinal_un hZF (fun κ hκ => (hs κ hκ).1), fun β hβ hinj => ?_⟩
  obtain ⟨κ, hκs, hβκ⟩ := (mem_un hZF).mp hβ
  have hsub : sub E κ (un hZF s) := fun x hx => (mem_un hZF).mpr ⟨κ, hκs, hx⟩
  exact (hs κ hκs).2 β hβκ (injects_trans hZF (injects_of_sub hZF hsub) hinj)

end OrdinalsAndWO


section RecursionAndHessenberg

variable {M : Type u} {E : M → M → Prop}

-- Restriction of a function f to a subset s
def isRestrict (E : M → M → Prop) (f s g : M) : Prop :=
  ∀ t, E t g ↔ E t f ∧ ∃ x y, E x s ∧ pair E x y t

lemma def_isRestrict : Definable E 3 (fun v => isRestrict E (v 0) (v 1) (v 2)) := by
  have inner : Definable E 6 (fun u => E (u 4) (u 1) ∧ pair E (u 4) (u 5) (u 3)) :=
    (Definable.mem 4 1).and (def_pair.rel3 4 5 3)
  have h : Definable E 4 (fun w => E (w 3) (w 2) ↔ E (w 3) (w 0) ∧ ∃ x, ∃ y, E x (w 1) ∧ pair E x y (w 3)) :=
    (Definable.mem 3 2).biimp ((Definable.mem 3 0).and (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl)))
  exact h.all.iff (fun v => by simp [isRestrict, Fin.snoc]; rfl)

lemma exists_restrict (hZF : modelsZF E) (f s : M) : ∃ g, isRestrict E f s g := by
  let P : M → Prop := fun t => ∃ x, ∃ y, E x s ∧ pair E x y t
  have hP : Definable E 1 (fun v => P (v 0)) :=
    ((Definable.const_mem_r 1 s).and (def_pair.rel3 1 2 0)).ex.ex.iff (fun v => by simp [P, Fin.snoc])
  obtain ⟨g, hg⟩ := zf_sep hZF P hP f
  exact ⟨g, fun t => hg t⟩

lemma restrict_val (hZF : modelsZF E) {f s g x y : M} (hr : isRestrict E f s g) :
    val E g x y ↔ E x s ∧ val E f x y := by
  rw [val_iff hZF, val_iff hZF, hr]
  constructor
  · rintro ⟨hf, x', y', hx', hp⟩
    obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
    exact ⟨hx', hf⟩
  · rintro ⟨hx, hf⟩
    exact ⟨hf, x, y, hx, pr_pair hZF x y⟩

lemma restrict_graph (hZF : modelsZF E) {f a s g : M}
    (hgf : graph E f a) (hsub : sub E s a) (hr : isRestrict E f s g) : graph E g s := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, huniq⟩ := hgf.1 x (hsub x hx)
    exact ⟨y, (restrict_val hZF hr).mpr ⟨hx, hy⟩, fun y' hy' => huniq y' ((restrict_val hZF hr).mp hy').2⟩
  · intro t ht
    obtain ⟨_, x, y, hx, hp⟩ := (hr t).mp ht
    exact ⟨x, y, hx, hp⟩

-- General Transfinite Recursion Theorem
def isAttempt (E : M → M → Prop) (G : M → M → Prop) (α f : M) : Prop :=
  graph E f α ∧ ∀ γ y, val E f γ y → ∃ g, isRestrict E f γ g ∧ G g y

lemma def_isAttempt {G : M → M → Prop} (hG : Definable E 2 (fun v => G (v 0) (v 1))) :
    Definable E 2 (fun v => isAttempt E G (v 0) (v 1)) := by
  have inner : Definable E 5 (fun u => isRestrict E (u 1) (u 2) (u 4) ∧ G (u 4) (u 3)) :=
    (def_isRestrict.rel3 1 2 4).and (hG.rel2 4 3)
  have h2 : Definable E 2 (fun v => ∀ γ, ∀ y, val E (v 1) γ y → ∃ g, isRestrict E (v 1) γ g ∧ G g y) :=
    ((def_val.rel3 1 2 3).imp (inner.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.all.iff
      (fun v => by simp [Fin.snoc])
  exact ((def_graph.rel2 1 0).and h2).iff (fun v => by simp [isAttempt])

lemma attempt_agree (hZF : modelsZF E) {G : M → M → Prop}
    (hGfun : ∀ γ f, ordinal E γ → graph E f γ → ∃! y, G f y)
    {α β f₁ f₂ : M} (hα : ordinal E α) (hβ : ordinal E β)
    (ha1 : isAttempt E G α f₁) (ha2 : isAttempt E G β f₂) :
    ∀ γ, E γ α → E γ β → ∀ y, val E f₁ γ y ↔ val E f₂ γ y := by
  let D : M → Prop := fun γ => E γ β ∧ ∃ y₁, ∃ y₂, val E f₁ γ y₁ ∧ val E f₂ γ y₂ ∧ y₁ ≠ y₂
  have hD : Definable E 1 (fun v => D (v 0)) := by
    have h1 : Definable E 3 (fun w => val E f₁ (w 0) (w 1)) :=
      ((def_val.rel3 3 0 1).fixLast f₁).iff (fun w => by simp [Fin.snoc])
    have h2 : Definable E 3 (fun w => val E f₂ (w 0) (w 2)) :=
      ((def_val.rel3 3 0 2).fixLast f₂).iff (fun w => by simp [Fin.snoc]; rfl)
    have h12 : Definable E 1 (fun v => ∃ y₁, ∃ y₂, val E f₁ (v 0) y₁ ∧ val E f₂ (v 0) y₂ ∧ y₁ ≠ y₂) :=
      (h1.and (h2.and (Definable.eq 1 2).not)).ex.ex.iff (fun v => by simp [Fin.snoc])
    exact ((Definable.const_mem_r 0 β).and h12).iff (fun v => by simp [D])
  obtain ⟨d, hd⟩ := zf_sep hZF D hD α
  have hd_emp : ∀ γ, ¬ E γ d := by
    by_contra hne
    push Not at hne
    obtain ⟨m, ⟨hmd, hmin⟩, _⟩ := ordinal_least hZF (fun x hx => ordinal_mem hZF hα ((hd x).mp hx).1) hne
    obtain ⟨hmα, hmβ, y₁, y₂, hv1, hv2, hne12⟩ := (hd m).mp hmd
    obtain ⟨g₁, hr1, hGg1⟩ := ha1.2 m y₁ hv1
    obtain ⟨g₂, hr2, hGg2⟩ := ha2.2 m y₂ hv2
    have hgg1 : graph E g₁ m := restrict_graph hZF ha1.1 (hα.1 m hmα) hr1
    have hgg2 : graph E g₂ m := restrict_graph hZF ha2.1 (hβ.1 m hmβ) hr2
    have hg_eq : g₁ = g₂ := by
      refine graph_ext hZF hgg1 hgg2 (fun x y => ?_)
      rw [restrict_val hZF hr1, restrict_val hZF hr2]
      refine and_congr_right (fun hxm => ?_)
      have hxα : E x α := hα.1 m hmα x hxm
      have hxβ : E x β := hβ.1 m hmβ x hxm
      constructor
      · intro h1
        obtain ⟨y', h2, _⟩ := ha2.1.1 x hxβ
        have heq : y = y' := by
          by_contra hne'
          rcases hmin x ((hd x).mpr ⟨hxα, hxβ, y, y', h1, h2, hne'⟩) with rfl | hlt
          · exact E_irrefl hZF m hxm
          · exact E_asymm hZF hxm hlt
        rwa [heq]
      · intro h2
        obtain ⟨y', h1, _⟩ := ha1.1.1 x hxα
        have heq : y' = y := by
          by_contra hne'
          rcases hmin x ((hd x).mpr ⟨hxα, hxβ, y', y, h1, h2, hne'⟩) with rfl | hlt
          · exact E_irrefl hZF m hxm
          · exact E_asymm hZF hxm hlt
        rwa [← heq]
    subst hg_eq
    obtain ⟨z, _, huniq⟩ := hGfun m g₁ (ordinal_mem hZF hα hmα) hgg1
    exact hne12 ((huniq y₁ hGg1).trans (huniq y₂ hGg2).symm)
  intro γ hγα hγβ y
  constructor
  · intro h1
    obtain ⟨y', h2, _⟩ := ha2.1.1 γ hγβ
    have : y = y' := by
      by_contra hne; exact hd_emp γ ((hd γ).mpr ⟨hγα, hγβ, y, y', h1, h2, hne⟩)
    rwa [this]
  · intro h2
    obtain ⟨y', h1, _⟩ := ha1.1.1 γ hγα
    have : y' = y := by
      by_contra hne; exact hd_emp γ ((hd γ).mpr ⟨hγα, hγβ, y', y, h1, h2, hne⟩)
    rwa [← this]

lemma attempt_uniq (hZF : modelsZF E) {G : M → M → Prop}
    (hGfun : ∀ γ f, ordinal E γ → graph E f γ → ∃! y, G f y)
    {α f₁ f₂ : M} (hα : ordinal E α) (ha1 : isAttempt E G α f₁) (ha2 : isAttempt E G α f₂) :
    f₁ = f₂ :=
  graph_ext hZF ha1.1 ha2.1 (fun x y => by
    constructor
    · intro h1; exact (attempt_agree hZF hGfun hα hα ha1 ha2 x (graph_val_dom hZF ha1.1 h1) (graph_val_dom hZF ha1.1 h1) y).mp h1
    · intro h2; exact (attempt_agree hZF hGfun hα hα ha1 ha2 x (graph_val_dom hZF ha2.1 h2) (graph_val_dom hZF ha2.1 h2) y).mpr h2)

lemma transfinite_rec (hZF : modelsZF E) (G : M → M → Prop)
    (hG : Definable E 2 (fun v => G (v 0) (v 1)))
    (hGfun : ∀ γ f, ordinal E γ → graph E f γ → ∃! y, G f y)
    {α : M} (hα : ordinal E α) :
    ∃! f, isAttempt E G α f := by
  have hex : ∀ β, ordinal E β → ∃ f, isAttempt E G β f := by
    by_contra h
    push Not at h
    let P : M → Prop := fun β => ¬ ∃ f, isAttempt E G β f
    have hP : Definable E 1 (fun v => P (v 0)) :=
      ((def_isAttempt hG).ex.iff (fun v => by simp [Fin.snoc])).not
    obtain ⟨lam₀, ⟨hlamord, hlamP, hlammin⟩, _⟩ := ordinal_least_pred hZF P hP (let ⟨β, hβ, hno⟩ := h; ⟨β, hβ, fun ⟨f, hf⟩ => hno f hf⟩)
    have hbelow : ∀ γ, E γ lam₀ → ∃! f, isAttempt E G γ f := by
      intro γ hglam
      have hγord := ordinal_mem hZF hlamord hglam
      have hexγ : ∃ f, isAttempt E G γ f := by
        by_contra hno
        rcases hlammin γ hγord hno with rfl | hlt
        · exact E_irrefl hZF lam₀ hglam
        · exact E_asymm hZF hglam hlt
      obtain ⟨f, hf⟩ := hexγ
      exact ⟨f, hf, fun f' hf' => attempt_uniq hZF hGfun hγord hf' hf⟩
    let Step : M → M → Prop := fun γ y => ∃ f, isAttempt E G γ f ∧ G f y
    have hStep : Definable E 2 (fun v => Step (v 0) (v 1)) :=
      (((def_isAttempt hG).rel2 0 2).and (hG.rel2 2 1)).ex.iff (fun v => by simp [Step, Fin.snoc])
    have hStep_fun : ∀ γ, E γ lam₀ → ∃! y, Step γ y := by
      intro γ hglam
      obtain ⟨f, hf, hf_uniq⟩ := hbelow γ hglam
      obtain ⟨y, hy, hy_uniq⟩ := hGfun γ f (ordinal_mem hZF hlamord hglam) hf.1
      refine ⟨y, ⟨f, hf, hy⟩, ?_⟩
      rintro y' ⟨f', hf', hy'⟩
      have := hf_uniq f' hf'; subst this
      exact hy_uniq y' hy'
    obtain ⟨F, hGF, hVF⟩ := zf_repl_graph hZF Step hStep lam₀ hStep_fun
    have hFatt : isAttempt E G lam₀ F := by
      refine ⟨hGF, fun γ y hvy => ?_⟩
      obtain ⟨hglam, fγ, hfγ, hGfγ⟩ := (hVF γ y).mp hvy
      obtain ⟨g, hrg⟩ := exists_restrict hZF F γ
      have hgg : graph E g γ := restrict_graph hZF hGF (hlamord.1 γ hglam) hrg
      have hgeq : g = fγ := by
        refine graph_ext hZF hgg hfγ.1 (fun δ z => ?_)
        rw [restrict_val hZF hrg]
        constructor
        · rintro ⟨hδγ, hFδz⟩
          obtain ⟨_, fδ, hfδ, hGfδ⟩ := (hVF δ z).mp hFδz
          have hδord := ordinal_mem hZF (ordinal_mem hZF hlamord hglam) hδγ
          obtain ⟨z', hz', _⟩ := hfγ.1.1 δ hδγ
          obtain ⟨g', hrg', hGg'⟩ := hfγ.2 δ z' hz'
          have hgg' : graph E g' δ := restrict_graph hZF hfγ.1 ((ordinal_mem hZF hlamord hglam).1 δ hδγ) hrg'
          -- Show g' = fδ because g' is an attempt on δ!
          have hg'_att : isAttempt E G δ g' := by
            refine ⟨hgg', fun η w hηw => ?_⟩
            obtain ⟨hηδ, hηfγ⟩ := (restrict_val hZF hrg').mp hηw
            obtain ⟨g'', hrg'', hGg''⟩ := hfγ.2 η w hηfγ
            have hsub_ηδ : sub E η δ := hδord.1 η hηδ
            have hrg''_g' : isRestrict E g' η g'' := by
              intro t
              rw [hrg'', hrg']
              constructor
              · rintro ⟨htf, x, y, hxη, hp⟩
                exact ⟨⟨htf, x, y, hsub_ηδ x hxη, hp⟩, x, y, hxη, hp⟩
              · rintro ⟨⟨htf, _⟩, x, y, hxη, hp⟩
                exact ⟨htf, x, y, hxη, hp⟩
            exact ⟨g'', hrg''_g', hGg''⟩
          have hg'_eq : g' = fδ := attempt_uniq hZF hGfun hδord hg'_att hfδ
          subst hg'_eq
          obtain ⟨w, _, huniq⟩ := hGfun δ g' hδord hgg'
          have hzz' : z = z' := (huniq z hGfδ).trans (huniq z' hGg').symm
          rwa [hzz']
        · intro hfγδz
          have hδγ := graph_val_dom hZF hfγ.1 hfγδz
          have hdlam := hlamord.1 γ hglam δ hδγ
          refine ⟨hδγ, (hVF δ z).mpr ⟨hdlam, ?_⟩⟩
          obtain ⟨g', hrg', hGg'⟩ := hfγ.2 δ z hfγδz
          have hδord := ordinal_mem hZF (ordinal_mem hZF hlamord hglam) hδγ
          have hgg' : graph E g' δ := restrict_graph hZF hfγ.1 ((ordinal_mem hZF hlamord hglam).1 δ hδγ) hrg'
          have hg'_att : isAttempt E G δ g' := by
            refine ⟨hgg', fun η w hηw => ?_⟩
            obtain ⟨hηδ, hηfγ⟩ := (restrict_val hZF hrg').mp hηw
            obtain ⟨g'', hrg'', hGg''⟩ := hfγ.2 η w hηfγ
            have hsub_ηδ : sub E η δ := hδord.1 η hηδ
            have hrg''_g' : isRestrict E g' η g'' := by
              intro t
              rw [hrg'', hrg']
              constructor
              · rintro ⟨htf, x, y, hxη, hp⟩
                exact ⟨⟨htf, x, y, hsub_ηδ x hxη, hp⟩, x, y, hxη, hp⟩
              · rintro ⟨⟨htf, _⟩, x, y, hxη, hp⟩
                exact ⟨htf, x, y, hxη, hp⟩
            exact ⟨g'', hrg''_g', hGg''⟩
          exact ⟨g', hg'_att, hGg'⟩
      subst hgeq
      exact ⟨g, hrg, hGfγ⟩
    exact hlamP ⟨F, hFatt⟩
  obtain ⟨f, hf⟩ := hex α hα
  exact ⟨f, hf, fun f' hf' => attempt_uniq hZF hGfun hα hf' hf⟩

-- Helper: infinite initial ordinals are limit ordinals, and ω is initial
lemma isInitial_limit (hZF : modelsZF E) {κ : M} (hκ : isInitial E κ) (hinf : sub E (omega hZF) κ) :
    ∀ α, E α κ → E (suc hZF α) κ := by
  intro α hακ
  have hαord := ordinal_mem hZF hκ.1 hακ
  have hsucord := ordinal_suc hZF hαord
  rcases ordinal_trichotomy hZF hsucord hκ.1 with h | heq | h
  · exact h
  · exfalso
    -- κ = suc α, and ω ⊆ κ, so we can shift ω inside κ to inject κ into α!
    let R : M → M → Prop := fun x y =>
      (x = α ∧ y = emp hZF) ∨
      (E x (omega hZF) ∧ y = suc hZF x) ∨
      (x ≠ α ∧ ¬ E x (omega hZF) ∧ y = x)
    have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
      have h1 : Definable E 2 (fun v => v 0 = α ∧ v 1 = emp hZF) :=
        (Definable.const_eq 0 α).and (Definable.const_eq 1 (emp hZF))
      have h2 : Definable E 2 (fun v => E (v 0) (omega hZF) ∧ successor E (v 0) (v 1)) :=
        (Definable.const_mem_r 0 (omega hZF)).and (def_successor.rel2 0 1)
      have h3 : Definable E 2 (fun v => v 0 ≠ α ∧ ¬ E (v 0) (omega hZF) ∧ v 1 = v 0) :=
        (Definable.const_eq 0 α).not.and ((Definable.const_mem_r 0 (omega hZF)).not.and (Definable.eq 1 0))
      refine (h1.or (h2.or h3)).iff (fun v => ?_)
      simp only [R]
      refine or_congr_right (or_congr_left (and_congr_right fun _ => ?_))
      exact ⟨fun hs => zf_ext hZF (fun t => (hs t).trans (mem_suc hZF).symm),
             fun he => he ▸ suc_successor hZF (v 0)⟩
    have hα_not_ω : ¬ E α (omega hZF) := by
      intro hαω
      have h1 : E (suc hZF α) (omega hZF) := suc_mem_omega hZF hαω
      rw [heq] at h1
      exact E_irrefl hZF κ (hinf κ h1)
    have hRfun : ∀ x, E x κ → ∃! y, R x y := by
      intro x _
      by_cases hxa : x = α
      · refine ⟨emp hZF, Or.inl ⟨hxa, rfl⟩, ?_⟩
        rintro y (⟨_, rfl⟩ | ⟨hxω, _⟩ | ⟨hne, _⟩)
        · rfl
        · exact (hα_not_ω (hxa ▸ hxω)).elim
        · exact (hne hxa).elim
      · by_cases hxω : E x (omega hZF)
        · refine ⟨suc hZF x, Or.inr (Or.inl ⟨hxω, rfl⟩), ?_⟩
          rintro y (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, hno, _⟩)
          · exact (hxa h).elim
          · rfl
          · exact (hno hxω).elim
        · refine ⟨x, Or.inr (Or.inr ⟨hxa, hxω, rfl⟩), ?_⟩
          rintro y (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩)
          · exact (hxa h).elim
          · exact (hxω h).elim
          · rfl
    obtain ⟨f, hgf, hvf⟩ := zf_repl_graph hZF R hR κ hRfun
    have hinj : injects E κ α := by
      refine ⟨f, hgf, ?_, ?_⟩
      · intro x y hxy
        obtain ⟨hxκ, hRxy⟩ := (hvf x y).mp hxy
        have hωsubα : sub E (omega hZF) α := by
          intro z hz
          have hzκ := hinf z hz
          rw [← heq, mem_suc hZF] at hzκ
          rcases hzκ with hzα | rfl
          · exact hzα
          · exact (hα_not_ω hz).elim
        rcases hRxy with ⟨_, rfl⟩ | ⟨hxω, rfl⟩ | ⟨hxa, _, rfl⟩
        · exact hωsubα (emp hZF) (emp_mem_omega hZF)
        · exact hωsubα (suc hZF x) (suc_mem_omega hZF hxω)
        · rw [← heq, mem_suc hZF] at hxκ
          exact hxκ.resolve_right hxa
      · intro x x' y h1 h2
        obtain ⟨_, hR1⟩ := (hvf x y).mp h1
        obtain ⟨_, hR2⟩ := (hvf x' y).mp h2
        have suc_ne_emp : ∀ z, suc hZF z ≠ emp hZF := fun z h =>
          emp_spec hZF z (h ▸ (mem_suc hZF).mpr (Or.inr rfl))
        have suc_inj : ∀ z z', ordinal E z → ordinal E z' → suc hZF z = suc hZF z' → z = z' := by
          intro z z' hz hz' hs
          have h1 : E z (suc hZF z') := hs ▸ (mem_suc hZF).mpr (Or.inr rfl)
          have h2 : E z' (suc hZF z) := hs.symm ▸ (mem_suc hZF).mpr (Or.inr rfl)
          rw [mem_suc hZF] at h1 h2
          rcases h1 with h1 | h1
          · rcases h2 with h2 | h2
            · exact (E_asymm hZF h1 h2).elim
            · exact h2.symm
          · exact h1
        rcases hR1 with ⟨rfl, rfl⟩ | ⟨hxω, rfl⟩ | ⟨hxa, hxω, rfl⟩ <;>
        rcases hR2 with ⟨rfl, hy⟩ | ⟨hx'ω, hy⟩ | ⟨hx'a, hx'ω, hy⟩
        · rfl
        · exact (suc_ne_emp x' hy.symm).elim
        · exact (hx'ω (hy ▸ emp_mem_omega hZF)).elim
        · exact (suc_ne_emp x hy).elim
        · exact suc_inj x x' (ordinal_mem hZF (ordinal_omega hZF) hxω)
            (ordinal_mem hZF (ordinal_omega hZF) hx'ω) hy
        · exact (hx'ω (hy ▸ suc_mem_omega hZF hxω)).elim
        · exact (hxω (hy.symm ▸ emp_mem_omega hZF)).elim
        · exact (hxω (hy.symm ▸ suc_mem_omega hZF hx'ω)).elim
        · exact hy
    exact hκ.2 α hακ hinj
  · exfalso
    rw [mem_suc hZF] at h
    rcases h with h | rfl
    · exact E_asymm hZF hακ h
    · exact E_irrefl hZF κ hακ

lemma isInitial_omega (hZF : modelsZF E) : isInitial E (omega hZF) := by
  refine ⟨ordinal_omega hZF, ?_⟩
  -- Prove by least counterexample in ω that no n ∈ ω has injects ω n
  by_contra h
  push Not at h
  let P : M → Prop := fun n => E n (omega hZF) ∧ injects E (omega hZF) n
  have hP : Definable E 1 (fun v => P (v 0)) :=
    (Definable.const_mem_r 0 (omega hZF)).and
      (((def_injects.rel2 1 0).fixLast (omega hZF)).iff (fun v => by simp [Fin.snoc]))
  obtain ⟨n₀, hn0ω, hn0inj⟩ := h
  obtain ⟨m, ⟨_, ⟨hmω, hminj⟩, hmmin⟩, _⟩ :=
    ordinal_least_pred hZF P hP ⟨n₀, ordinal_mem hZF (ordinal_omega hZF) hn0ω, hn0ω, hn0inj⟩
  rcases omega_cases hZF hmω with rfl | ⟨k, hkω, rfl⟩
  · rcases hminj with ⟨f, hgf, hrf, _⟩
    obtain ⟨y, hy, _⟩ := hgf.1 (emp hZF) (emp_mem_omega hZF)
    exact emp_spec hZF y (hrf (emp hZF) y hy)
  · -- m = suc k; remove preimage of k (if any) from ω to get injects ω k!
    rcases hminj with ⟨f, hgf, hrf, hif⟩
    have hinjk : injects E (omega hZF) k := by
      by_cases hhit : ∃ x, E x (omega hZF) ∧ val E f x k
      · obtain ⟨x₀, hx0ω, hx0k⟩ := hhit
        let R : M → M → Prop := fun x y =>
          (E x x₀ ∧ val E f x y) ∨ (¬ E x x₀ ∧ val E f (suc hZF x) y)
        have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
          have hv1 : Definable E 2 (fun v => val E f (v 0) (v 1)) :=
            ((def_val.rel3 2 0 1).fixLast f).iff (fun v => by simp [Fin.snoc])
          have hv2 : Definable E 2 (fun v => ∃ z, successor E (v 0) z ∧ val E f z (v 1)) :=
            ((def_successor.rel2 0 2).and
              (((def_val.rel3 3 2 1).fixLast f).iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff
              (fun v => by simp [Fin.snoc])
          refine (((Definable.const_mem_r 0 x₀).and hv1).or ((Definable.const_mem_r 0 x₀).not.and hv2)).iff (fun v => ?_)
          simp only [R]
          refine or_congr_right (and_congr_right fun _ => ⟨?_, ?_⟩)
          · rintro ⟨z, hz, hfz⟩
            have : z = suc hZF (v 0) := zf_ext hZF (fun t => (hz t).trans (mem_suc hZF).symm)
            rwa [← this]
          · intro h; exact ⟨suc hZF (v 0), suc_successor hZF (v 0), h⟩
        have hRfun : ∀ x, E x (omega hZF) → ∃! y, R x y := by
          intro x hx
          by_cases hlt : E x x₀
          · obtain ⟨y, hy, hu⟩ := hgf.1 x hx
            exact ⟨y, Or.inl ⟨hlt, hy⟩, fun y' h => by rcases h with ⟨_, h'⟩ | ⟨hno, _⟩; exact hu y' h'; exact (hno hlt).elim⟩
          · obtain ⟨y, hy, hu⟩ := hgf.1 (suc hZF x) (suc_mem_omega hZF hx)
            exact ⟨y, Or.inr ⟨hlt, hy⟩, fun y' h => by rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exact (hlt h').elim; exact hu y' h'⟩
        obtain ⟨g, hgg, hvg⟩ := zf_repl_graph hZF R hR (omega hZF) hRfun
        refine ⟨g, hgg, ?_, ?_⟩
        · intro x y hxy
          obtain ⟨hxω, hRxy⟩ := (hvg x y).mp hxy
          have hne_k : ∀ x', val E f x' y → x' ≠ x₀ → E y k := by
            intro x' hfx' hne
            have hy := hrf x' y hfx'
            rw [mem_suc hZF] at hy
            exact hy.resolve_right (fun hyk => hne (hif x' x₀ k (hyk ▸ hfx') hx0k))
          rcases hRxy with ⟨hlt, hfx⟩ | ⟨hnlt, hfsx⟩
          · exact hne_k x hfx (fun he => E_irrefl hZF x₀ (he ▸ hlt))
          · refine hne_k (suc hZF x) hfsx (fun he => ?_)
            have : E x x₀ := he ▸ (mem_suc hZF).mpr (Or.inr rfl)
            exact hnlt this
        · intro x₁ x₂ y h1 h2
          obtain ⟨hx1, hR1⟩ := (hvg x₁ y).mp h1
          obtain ⟨hx2, hR2⟩ := (hvg x₂ y).mp h2
          have suc_inj : ∀ z z', E z (omega hZF) → E z' (omega hZF) → suc hZF z = suc hZF z' → z = z' := by
            intro z z' hz hz' hs
            have h1 := hs ▸ (mem_suc hZF).mpr (Or.inr rfl)
            have h2 := hs.symm ▸ (mem_suc hZF).mpr (Or.inr rfl)
            rw [mem_suc hZF] at h1 h2
            rcases h1 with h1 | h1
            · rcases h2 with h2 | h2
              · exact (E_asymm hZF h1 h2).elim
              · exact h2.symm
            · exact h1
          rcases hR1 with ⟨hlt1, hf1⟩ | ⟨hnlt1, hf1⟩ <;> rcases hR2 with ⟨hlt2, hf2⟩ | ⟨hnlt2, hf2⟩
          · exact hif x₁ x₂ y hf1 hf2
          · have he := hif x₁ (suc hZF x₂) y hf1 hf2
            have hx2_lt : E x₂ x₀ := (ordinal_omega hZF).1 x₁ hx1 x₂ (he ▸ (mem_suc hZF).mpr (Or.inr rfl)) |> fun _ =>
              (ordinal_mem hZF (ordinal_omega hZF) hx0ω).1 x₁ hlt1 x₂ (he ▸ (mem_suc hZF).mpr (Or.inr rfl))
            exact (hnlt2 hx2_lt).elim
          · have he := hif (suc hZF x₁) x₂ y hf1 hf2
            have hx1_lt : E x₁ x₀ :=
              (ordinal_mem hZF (ordinal_omega hZF) hx0ω).1 x₂ hlt2 x₁ (he.symm ▸ (mem_suc hZF).mpr (Or.inr rfl))
            exact (hnlt1 hx1_lt).elim
          · exact suc_inj x₁ x₂ hx1 hx2 (hif (suc hZF x₁) (suc hZF x₂) y hf1 hf2)
      · refine ⟨f, hgf, ?_, hif⟩
        intro x y hxy
        have hy := hrf x y hxy
        rw [mem_suc hZF] at hy
        exact hy.resolve_right (fun hyk => hhit ⟨x, graph_val_dom hZF hgf hxy, hyk ▸ hxy⟩)
    rcases hmmin k (ordinal_mem hZF (ordinal_omega hZF) hkω) ⟨hkω, hinjk⟩ with heq | hlt
    · have hk : E k (suc hZF k) := (mem_suc hZF).mpr (Or.inr rfl); rw [heq] at hk; exact E_irrefl hZF k hk
    · exact E_asymm hZF ((mem_suc hZF).mpr (Or.inr rfl)) hlt

-- Finite cardinal arithmetic in ω: for a, b ∈ ω, a × b injects into some c ∈ ω
lemma fin_dsum_omega (hZF : modelsZF E) {a b : M} (ha : E a (omega hZF)) (hb : E b (omega hZF)) :
    ∃ c, E c (omega hZF) ∧ injects E (dsum hZF a b) c := by
  -- Prove for fixed a by least counterexample b ∈ ω
  by_contra h
  let P : M → Prop := fun b' => E b' (omega hZF) ∧ ¬ ∃ c, E c (omega hZF) ∧ injects E (dsum hZF a b') c
  have hP : Definable E 1 (fun v => P (v 0)) := by
    let IsDSum : M → M → Prop := fun b' s =>
      ∀ t, E t s ↔ (∃ x, E x a ∧ pair E (emp hZF) x t) ∨ (∃ y, E y b' ∧ pair E (suc hZF (emp hZF)) y t)
    have hIsDSum : Definable E 2 (fun v => IsDSum (v 0) (v 1)) := by
      have h1 : Definable E 3 (fun w => ∃ x, E x a ∧ pair E (emp hZF) x (w 2)) :=
        ((Definable.const_mem_r 3 a).and
          (((def_pair.rel3 4 3 2).fixLast (emp hZF)).iff (fun u => by simp [Fin.snoc]; rfl))).ex.iff
          (fun w => by simp [Fin.snoc]; rfl)
      have h2 : Definable E 3 (fun w => ∃ y, E y (w 0) ∧ pair E (suc hZF (emp hZF)) y (w 2)) :=
        ((Definable.mem 3 0).and
          (((def_pair.rel3 4 3 2).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl))).ex.iff
          (fun w => by simp [Fin.snoc]; rfl)
      exact ((Definable.mem 2 1).biimp (h1.or h2)).all.iff (fun v => by simp [IsDSum, Fin.snoc])
    have hex : Definable E 1 (fun v => ∃ c, E c (omega hZF) ∧ ∃ s, IsDSum (v 0) s ∧ injects E s c) := by
      have inner : Definable E 3 (fun u => IsDSum (u 0) (u 2) ∧ injects E (u 2) (u 1)) :=
        (hIsDSum.rel2 0 2).and (def_injects.rel2 2 1)
      have hex' : Definable E 2 (fun w => ∃ s, IsDSum (w 0) s ∧ injects E s (w 1)) :=
        inner.ex.iff (fun w => by simp [Fin.snoc])
      exact ((Definable.const_mem_r 1 (omega hZF)).and hex').ex.iff (fun v => by simp [Fin.snoc])
    refine ((Definable.const_mem_r 0 (omega hZF)).and hex.not).iff (fun v => ?_)
    simp only [P]
    refine and_congr_right fun _ => not_congr (exists_congr fun c => and_congr_right fun _ => ?_)
    have hdsum_spec : IsDSum (v 0) (dsum hZF a (v 0)) := by
      intro t
      rw [dsum, mem_bun hZF, mem_cart hZF, mem_cart hZF]
      constructor
      · rintro (⟨i, x, hi, hx, rfl⟩ | ⟨i, y, hi, hy, rfl⟩)
        · rw [mem_sng hZF] at hi; subst hi; exact Or.inl ⟨x, hx, pr_pair hZF _ _⟩
        · rw [mem_sng hZF] at hi; subst hi; exact Or.inr ⟨y, hy, pr_pair hZF _ _⟩
      · rintro (⟨x, hx, hp⟩ | ⟨y, hy, hp⟩)
        · exact Or.inl ⟨emp hZF, x, (mem_sng hZF).mpr rfl, hx, pair_eq hZF hp⟩
        · exact Or.inr ⟨suc hZF (emp hZF), y, (mem_sng hZF).mpr rfl, hy, pair_eq hZF hp⟩
    exact ⟨fun ⟨s, hs, hinj⟩ => by
             have : s = dsum hZF a (v 0) := zf_ext hZF (fun t => (hs t).trans (hdsum_spec t).symm)
             rwa [← this],
           fun hinj => ⟨dsum hZF a (v 0), hdsum_spec, hinj⟩⟩
  obtain ⟨m, ⟨_, ⟨hmω, hmP⟩, hmmin⟩, _⟩ :=
    ordinal_least_pred hZF P hP ⟨b, ordinal_mem hZF (ordinal_omega hZF) hb, hb, h⟩
  rcases omega_cases hZF hmω with rfl | ⟨k, hkω, rfl⟩
  · -- b = 0: dsum a 0 injects into a
    apply hmP
    refine ⟨a, ha, ?_⟩
    let R : M → M → Prop := fun t y => pair E (emp hZF) y t
    have hR : Definable E 2 (fun v => R (v 0) (v 1)) :=
      ((def_pair.rel3 2 1 0).fixLast (emp hZF)).iff (fun v => by simp [R, Fin.snoc])
    obtain ⟨f, hgf, hvf⟩ := zf_repl_graph hZF R hR (dsum hZF a (emp hZF)) (fun t ht => by
      rw [dsum, mem_bun hZF, mem_cart hZF, mem_cart hZF] at ht
      rcases ht with ⟨i, x, hi, _, rfl⟩ | ⟨_, _, _, hy, _⟩
      · rw [mem_sng hZF] at hi; subst hi
        exact ⟨x, pr_pair hZF _ _, fun y' hp => (pair_inj hZF (pair_eq hZF hp)).2.symm⟩
      · exact (emp_spec hZF _ hy).elim)
    refine ⟨f, hgf, ?_, ?_⟩
    · intro t y hty
      obtain ⟨ht, hp⟩ := (hvf t y).mp hty
      rw [dsum, mem_bun hZF, mem_cart hZF, mem_cart hZF] at ht
      rcases ht with ⟨i, x, hi, hx, rfl⟩ | ⟨_, _, _, hy, _⟩
      · rw [mem_sng hZF] at hi; subst hi
        obtain ⟨_, rfl⟩ := pair_inj hZF (pair_eq hZF hp); exact hx
      · exact (emp_spec hZF _ hy).elim
    · intro t₁ t₂ y h1 h2
      obtain ⟨_, hp1⟩ := (hvf t₁ y).mp h1
      obtain ⟨_, hp2⟩ := (hvf t₂ y).mp h2
      exact (pair_eq hZF hp1).trans (pair_eq hZF hp2).symm
  · -- m = suc k: by minimality of m, dsum a k injects into some c ∈ ω, so dsum a (suc k) injects into suc c!
    have hexk : ∃ c, E c (omega hZF) ∧ injects E (dsum hZF a k) c := by
      by_contra hno
      rcases hmmin k (ordinal_mem hZF (ordinal_omega hZF) hkω) ⟨hkω, hno⟩ with heq | hlt
      · have hk : E k (suc hZF k) := (mem_suc hZF).mpr (Or.inr rfl); rw [heq] at hk; exact E_irrefl hZF k hk
      · exact E_asymm hZF ((mem_suc hZF).mpr (Or.inr rfl)) hlt
    obtain ⟨c, hcω, g, hgg, hrg, hig⟩ := hexk
    apply hmP
    refine ⟨suc hZF c, suc_mem_omega hZF hcω, ?_⟩
    let lastPt := pr hZF (suc hZF (emp hZF)) k
    let R : M → M → Prop := fun t y => (t = lastPt ∧ y = c) ∨ (t ≠ lastPt ∧ val E g t y)
    have hR : Definable E 2 (fun v => R (v 0) (v 1)) :=
      ((Definable.const_eq 0 lastPt).and (Definable.const_eq 1 c)).or
        ((Definable.const_eq 0 lastPt).not.and
          (((def_val.rel3 2 0 1).fixLast g).iff (fun v => by simp [Fin.snoc])))
    have hmem_old : ∀ t, E t (dsum hZF a (suc hZF k)) → t ≠ lastPt → E t (dsum hZF a k) := by
      intro t ht hne
      rw [dsum, mem_bun hZF, mem_cart hZF, mem_cart hZF] at ht ⊢
      rcases ht with h1 | ⟨i, y, hi, hy, rfl⟩
      · exact Or.inl h1
      · rw [mem_sng hZF] at hi; subst hi
        rw [mem_suc hZF] at hy
        rcases hy with hy | rfl
        · exact Or.inr ⟨suc hZF (emp hZF), y, (mem_sng hZF).mpr rfl, hy, rfl⟩
        · exact (hne rfl).elim
    obtain ⟨f, hgf, hvf⟩ := zf_repl_graph hZF R hR (dsum hZF a (suc hZF k)) (fun t ht => by
      by_cases hteq : t = lastPt
      · exact ⟨c, Or.inl ⟨hteq, rfl⟩, fun y h => by rcases h with ⟨_, rfl⟩ | ⟨hno, _⟩; rfl; exact (hno hteq).elim⟩
      · obtain ⟨y, hy, hu⟩ := hgg.1 t (hmem_old t ht hteq)
        exact ⟨y, Or.inr ⟨hteq, hy⟩, fun y' h => by rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exact (hteq h').elim; exact hu y' h'⟩)
    refine ⟨f, hgf, ?_, ?_⟩
    · intro t y hty
      obtain ⟨_, ⟨_, rfl⟩ | ⟨_, hgy⟩⟩ := (hvf t y).mp hty
      · exact (mem_suc hZF).mpr (Or.inr rfl)
      · exact (mem_suc hZF).mpr (Or.inl (hrg t y hgy))
    · intro t₁ t₂ y h1 h2
      obtain ⟨_, ⟨rfl, hyc1⟩ | ⟨hne1, hg1⟩⟩ := (hvf t₁ y).mp h1 <;>
      obtain ⟨_, ⟨rfl, hyc2⟩ | ⟨hne2, hg2⟩⟩ := (hvf t₂ y).mp h2
      · rfl
      · exact (E_irrefl hZF c (hyc1 ▸ hrg t₂ y hg2)).elim
      · exact (E_irrefl hZF c (hyc2 ▸ hrg t₁ y hg1)).elim
      · exact hig t₁ t₂ y hg1 hg2

lemma fin_cart_omega (hZF : modelsZF E) {a b : M} (ha : E a (omega hZF)) (hb : E b (omega hZF)) :
    ∃ c, E c (omega hZF) ∧ injects E (cart hZF a b) c := by
  by_contra h
  let P : M → Prop := fun b' => E b' (omega hZF) ∧ ¬ ∃ c, E c (omega hZF) ∧ injects E (cart hZF a b') c
  have hP : Definable E 1 (fun v => P (v 0)) := by
    let IsCart : M → M → Prop := fun b' s => ∀ t, E t s ↔ ∃ x, ∃ y, E x a ∧ E y b' ∧ pair E x y t
    have hIsCart : Definable E 2 (fun v => IsCart (v 0) (v 1)) := by
      have inner : Definable E 5 (fun u => E (u 3) a ∧ E (u 4) (u 0) ∧ pair E (u 3) (u 4) (u 2)) :=
        (Definable.const_mem_r 3 a).and ((Definable.mem 4 0).and (def_pair.rel3 3 4 2))
      exact ((Definable.mem 2 1).biimp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
        (fun v => by simp [IsCart, Fin.snoc])
    have hex : Definable E 1 (fun v => ∃ c, E c (omega hZF) ∧ ∃ s, IsCart (v 0) s ∧ injects E s c) := by
      have inner : Definable E 3 (fun u => IsCart (u 0) (u 2) ∧ injects E (u 2) (u 1)) :=
        (hIsCart.rel2 0 2).and (def_injects.rel2 2 1)
      have hex' : Definable E 2 (fun w => ∃ s, IsCart (w 0) s ∧ injects E s (w 1)) :=
        inner.ex.iff (fun w => by simp [Fin.snoc])
      exact ((Definable.const_mem_r 1 (omega hZF)).and hex').ex.iff (fun v => by simp [Fin.snoc])
    refine ((Definable.const_mem_r 0 (omega hZF)).and hex.not).iff (fun v => ?_)
    simp only [P]
    refine and_congr_right fun _ => not_congr (exists_congr fun c => and_congr_right fun _ => ?_)
    have hc_spec : IsCart (v 0) (cart hZF a (v 0)) := fun t => by
      rw [mem_cart hZF]; exact exists_congr fun x => exists_congr fun y =>
        and_congr_right fun _ => and_congr_right fun _ => ⟨fun he => he ▸ pr_pair hZF x y, pair_eq hZF⟩
    exact ⟨fun ⟨s, hs, hinj⟩ => by
             have : s = cart hZF a (v 0) := zf_ext hZF (fun t => (hs t).trans (hc_spec t).symm)
             rwa [← this],
           fun hinj => ⟨cart hZF a (v 0), hc_spec, hinj⟩⟩
  obtain ⟨m, ⟨_, ⟨hmω, hmP⟩, hmmin⟩, _⟩ :=
    ordinal_least_pred hZF P hP ⟨b, ordinal_mem hZF (ordinal_omega hZF) hb, hb, h⟩
  rcases omega_cases hZF hmω with rfl | ⟨k, hkω, rfl⟩
  · apply hmP
    refine ⟨emp hZF, emp_mem_omega hZF, injects_of_sub hZF (fun t ht => ?_)⟩
    obtain ⟨_, _, _, hy, _⟩ := (mem_cart hZF).mp ht
    exact (emp_spec hZF _ hy).elim
  · have hexk : ∃ c, E c (omega hZF) ∧ injects E (cart hZF a k) c := by
      by_contra hno
      rcases hmmin k (ordinal_mem hZF (ordinal_omega hZF) hkω) ⟨hkω, hno⟩ with heq | hlt
      · have hk : E k (suc hZF k) := (mem_suc hZF).mpr (Or.inr rfl); rw [heq] at hk; exact E_irrefl hZF k hk
      · exact E_asymm hZF ((mem_suc hZF).mpr (Or.inr rfl)) hlt
    obtain ⟨c, hcω, g, hgg, hrg, hig⟩ := hexk
    obtain ⟨d, hdω, hd_inj⟩ := fin_dsum_omega hZF hcω ha
    apply hmP
    refine ⟨d, hdω, injects_trans hZF ?_ hd_inj⟩
    -- Inject cart a (suc k) into dsum c a
    let R : M → M → Prop := fun t z =>
      (∃ x, ∃ y, E x a ∧ E y k ∧ pair E x y t ∧ ∃ u, val E g t u ∧ pair E (emp hZF) u z) ∨
      (∃ x, E x a ∧ pair E x k t ∧ pair E (suc hZF (emp hZF)) x z)
    have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
      have h1a : Definable E 5 (fun u => val E g (u 0) (u 4) ∧ pair E (emp hZF) (u 4) (u 1)) :=
        (((def_val.rel3 5 0 4).fixLast g).iff (fun u => by simp [Fin.snoc]; rfl)).and
          (((def_pair.rel3 5 4 1).fixLast (emp hZF)).iff (fun u => by simp [Fin.snoc]; rfl))
      have h1 : Definable E 4 (fun w => E (w 2) a ∧ E (w 3) k ∧ pair E (w 2) (w 3) (w 0) ∧
          ∃ u, val E g (w 0) u ∧ pair E (emp hZF) u (w 1)) :=
        (Definable.const_mem_r 2 a).and ((Definable.const_mem_r 3 k).and
          ((def_pair.rel3 2 3 0).and (h1a.ex.iff (fun w => by simp [Fin.snoc]))))
      have h2 : Definable E 3 (fun w => E (w 2) a ∧ pair E (w 2) k (w 0) ∧ pair E (suc hZF (emp hZF)) (w 2) (w 1)) :=
        (Definable.const_mem_r 2 a).and
          ((((def_pair.rel3 2 3 0).fixLast k).iff (fun w => by simp [Fin.snoc]; rfl)).and
           (((def_pair.rel3 3 2 1).fixLast (suc hZF (emp hZF))).iff (fun w => by simp [Fin.snoc]; rfl)))
      have h1' : Definable E 2 (fun v => ∃ x, ∃ y, E x a ∧ E y k ∧ pair E x y (v 0) ∧ ∃ u, val E g (v 0) u ∧ pair E (emp hZF) u (v 1)) :=
        h1.ex.ex.iff (fun v => by simp [Fin.snoc])
      have h2' : Definable E 2 (fun v => ∃ x, E x a ∧ pair E x k (v 0) ∧ pair E (suc hZF (emp hZF)) x (v 1)) :=
        h2.ex.iff (fun v => by simp [Fin.snoc])
      exact (h1'.or h2').iff (fun v => by simp [R])
    have emp_ne_one : emp hZF ≠ suc hZF (emp hZF) := fun he => by
      have h0 : E (emp hZF) (suc hZF (emp hZF)) := (mem_suc hZF).mpr (Or.inr rfl)
      rw [← he] at h0; exact emp_spec hZF _ h0
    have hRfun : ∀ t, E t (cart hZF a (suc hZF k)) → ∃! z, R t z := by
      intro t ht
      obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cart hZF).mp ht
      rw [mem_suc hZF] at hy
      rcases hy with hyk | hykeq
      · obtain ⟨u, hgu, _⟩ := hgg.1 (pr hZF x y) (pr_mem_cart hZF hx hyk)
        refine ⟨pr hZF (emp hZF) u, Or.inl ⟨x, y, hx, hyk, pr_pair hZF x y, u, hgu, pr_pair hZF _ _⟩, ?_⟩
        rintro z (⟨_, _, _, _, _, u', hgu', hpz⟩ | ⟨x', _, hp', _⟩)
        · have := graph_val_uniq hZF hgg hgu' hgu; subst this
          exact pair_eq hZF hpz
        · obtain ⟨_, hykeq'⟩ := pair_inj hZF (pair_eq hZF hp')
          exact (E_irrefl hZF y (hykeq' ▸ hyk)).elim
      · subst hykeq
        refine ⟨pr hZF (suc hZF (emp hZF)) x, Or.inr ⟨x, hx, pr_pair hZF x y, pr_pair hZF _ _⟩, ?_⟩
        rintro z (⟨_, y', _, hy'k, hp', _⟩ | ⟨x', _, hp', hpz⟩)
        · obtain ⟨_, heq⟩ := pair_inj hZF (pair_eq hZF hp')
          exact (E_irrefl hZF y (heq ▸ hy'k)).elim
        · obtain ⟨rfl, _⟩ := pair_inj hZF (pair_eq hZF hp')
          exact pair_eq hZF hpz
    obtain ⟨f, hgf, hvf⟩ := zf_repl_graph hZF R hR (cart hZF a (suc hZF k)) hRfun
    refine ⟨f, hgf, ?_, ?_⟩
    · intro t z htz
      obtain ⟨_, ⟨_, _, _, _, _, u, hgu, hpz⟩ | ⟨x, hx, _, hpz⟩⟩ := (hvf t z).mp htz
      · rw [pair_eq hZF hpz, dsum, mem_bun hZF]
        exact Or.inl (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) (hrg t u hgu))
      · rw [pair_eq hZF hpz, dsum, mem_bun hZF]
        exact Or.inr (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) hx)
    · intro t₁ t₂ z h1 h2
      obtain ⟨_, ⟨_, _, _, _, _, u₁, hg1, hp1⟩ | ⟨x₁, _, hpt1, hp1⟩⟩ := (hvf t₁ z).mp h1 <;>
      obtain ⟨_, ⟨_, _, _, _, _, u₂, hg2, hp2⟩ | ⟨x₂, _, hpt2, hp2⟩⟩ := (hvf t₂ z).mp h2
      · obtain ⟨_, rfl⟩ := pair_inj hZF ((pair_eq hZF hp1).symm.trans (pair_eq hZF hp2))
        exact hig t₁ t₂ u₁ hg1 hg2
      · obtain ⟨h01, _⟩ := pair_inj hZF ((pair_eq hZF hp1).symm.trans (pair_eq hZF hp2))
        exact (emp_ne_one h01).elim
      · obtain ⟨h10, _⟩ := pair_inj hZF ((pair_eq hZF hp1).symm.trans (pair_eq hZF hp2))
        exact (emp_ne_one h10.symm).elim
      · obtain ⟨_, rfl⟩ := pair_inj hZF ((pair_eq hZF hp1).symm.trans (pair_eq hZF hp2))
        exact (pair_eq hZF hpt1).trans (pair_eq hZF hpt2).symm

-- Hessenberg's Theorem: for every infinite initial ordinal κ, κ × κ injects into κ
lemma hessenberg (hZF : modelsZF E) {κ : M} (hκ : isInitial E κ) (hinf : sub E (omega hZF) κ) :
    injects E (cart hZF κ κ) κ := by
  by_contra hno
  let P : M → Prop := fun μ => isInitial E μ ∧ sub E (omega hZF) μ ∧ ¬ injects E (cart hZF μ μ) μ
  have hP : Definable E 1 (fun v => P (v 0)) := by
    have hinit : Definable E 1 (fun v => isInitial E (v 0)) :=
      (def_ordinal.rel1 0).and (((Definable.mem 1 0).imp (def_injects.rel2 0 1).not).all.iff
        (fun v => by simp [Fin.snoc]))
    have hinf_def : Definable E 1 (fun v => sub E (omega hZF) (v 0)) :=
      ((def_sub.rel2 1 0).fixLast (omega hZF)).iff (fun v => by simp [Fin.snoc])
    have hcart_def : Definable E 2 (fun v => ∀ t, E t (v 1) ↔ ∃ x, ∃ y, E x (v 0) ∧ E y (v 0) ∧ pair E x y t) := by
      have inner : Definable E 5 (fun u => E (u 3) (u 0) ∧ E (u 4) (u 0) ∧ pair E (u 3) (u 4) (u 2)) :=
        (Definable.mem 3 0).and ((Definable.mem 4 0).and (def_pair.rel3 3 4 2))
      exact ((Definable.mem 2 1).biimp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
        (fun v => by simp [Fin.snoc])
    have hnoinj : Definable E 1 (fun v => ¬ ∃ c, (∀ t, E t c ↔ ∃ x, ∃ y, E x (v 0) ∧ E y (v 0) ∧ pair E x y t) ∧ injects E c (v 0)) :=
      ((hcart_def.and (def_injects.rel2 1 0)).ex.iff (fun v => by simp [Fin.snoc])).not
    refine (hinit.and (hinf_def.and hnoinj)).iff (fun v => ?_)
    simp only [P]
    refine and_congr_right fun _ => and_congr_right fun _ => not_congr ⟨?_, ?_⟩
    · rintro ⟨c, hc, hinj⟩
      have hceq : c = cart hZF (v 0) (v 0) := zf_ext hZF (fun t => by
        rw [hc t, mem_cart hZF]
        exact exists_congr fun x => exists_congr fun y => and_congr_right fun _ =>
          and_congr_right fun _ => ⟨pair_eq hZF, fun he => he ▸ pr_pair hZF x y⟩)
      rwa [← hceq]
    · intro hinj
      exact ⟨cart hZF (v 0) (v 0), fun t => by
        rw [mem_cart hZF]
        exact exists_congr fun x => exists_congr fun y => and_congr_right fun _ =>
          and_congr_right fun _ => ⟨fun he => he ▸ pr_pair hZF x y, pair_eq hZF⟩, hinj⟩
  obtain ⟨κ₀, ⟨_, ⟨hκ0init, hκ0inf, hκ0no⟩, hκ0min⟩, _⟩ :=
    ordinal_least_pred hZF P hP ⟨κ, hκ.1, hκ, hinf, hno⟩
  -- Define Gödel well-order on cart κ₀ κ₀
  let Glt : M → M → M → M → Prop := fun a₁ a₂ b₁ b₂ =>
    E (bun hZF a₁ a₂) (bun hZF b₁ b₂) ∨
    (bun hZF a₁ a₂ = bun hZF b₁ b₂ ∧ (E a₁ b₁ ∨ (a₁ = b₁ ∧ E a₂ b₂)))
  let Rpred : M → Prop := fun t => ∃ p, ∃ q, pair E p q t ∧
    ∃ a₁, ∃ a₂, ∃ b₁, ∃ b₂, E a₁ κ₀ ∧ E a₂ κ₀ ∧ E b₁ κ₀ ∧ E b₂ κ₀ ∧
      pair E a₁ a₂ p ∧ pair E b₁ b₂ q ∧ Glt a₁ a₂ b₁ b₂
  have hRpred : Definable E 1 (fun v => Rpred (v 0)) := by
    let IsBun : M → M → M → Prop := fun x y u => ∀ z, E z u ↔ E z x ∨ E z y
    have hIsBun : Definable E 3 (fun v => IsBun (v 0) (v 1) (v 2)) :=
      ((Definable.mem 3 2).biimp ((Definable.mem 3 0).or (Definable.mem 3 1))).all.iff
        (fun v => by simp [IsBun, Fin.snoc]; rfl)
    have hGlt_def : Definable E 4 (fun v => Glt (v 0) (v 1) (v 2) (v 3)) := by
      have inner : Definable E 6 (fun u => IsBun (u 0) (u 1) (u 4) ∧ IsBun (u 2) (u 3) (u 5) ∧
          (E (u 4) (u 5) ∨ (u 4 = u 5 ∧ (E (u 0) (u 2) ∨ (u 0 = u 2 ∧ E (u 1) (u 3)))))) :=
        (hIsBun.rel3 0 1 4).and ((hIsBun.rel3 2 3 5).and
          ((Definable.mem 4 5).or ((Definable.eq 4 5).and
            ((Definable.mem 0 2).or ((Definable.eq 0 2).and (Definable.mem 1 3))))))
      refine (inner.ex.ex.iff (fun v => ?_))
      simp only [Fin.snoc]
      constructor
      · rintro ⟨u₁, u₂, hu1, hu2, h⟩
        have e1 : u₁ = bun hZF (v 0) (v 1) := zf_ext hZF (fun z => (hu1 z).trans (mem_bun hZF).symm)
        have e2 : u₂ = bun hZF (v 2) (v 3) := zf_ext hZF (fun z => (hu2 z).trans (mem_bun hZF).symm)
        subst e1; subst e2; exact h
      · intro h
        exact ⟨bun hZF (v 0) (v 1), bun hZF (v 2) (v 3), fun _ => mem_bun hZF, fun _ => mem_bun hZF, h⟩
    have inner : Definable E 7 (fun u => E (u 3) κ₀ ∧ E (u 4) κ₀ ∧ E (u 5) κ₀ ∧ E (u 6) κ₀ ∧
        pair E (u 3) (u 4) (u 1) ∧ pair E (u 5) (u 6) (u 2) ∧ Glt (u 3) (u 4) (u 5) (u 6)) :=
      (Definable.const_mem_r 3 κ₀).and ((Definable.const_mem_r 4 κ₀).and
        ((Definable.const_mem_r 5 κ₀).and ((Definable.const_mem_r 6 κ₀).and
          ((def_pair.rel3 3 4 1).and ((def_pair.rel3 5 6 2).and (hGlt_def.rel4 3 4 5 6))))))
    have outer : Definable E 3 (fun w => pair E (w 1) (w 2) (w 0) ∧
        ∃ a₁, ∃ a₂, ∃ b₁, ∃ b₂, E a₁ κ₀ ∧ E a₂ κ₀ ∧ E b₁ κ₀ ∧ E b₂ κ₀ ∧
          pair E a₁ a₂ (w 1) ∧ pair E b₁ b₂ (w 2) ∧ Glt a₁ a₂ b₁ b₂) :=
      (def_pair.rel3 1 2 0).and (inner.ex.ex.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))
    exact outer.ex.ex.iff (fun v => by simp [Rpred, Fin.snoc])
  obtain ⟨r, hr⟩ := zf_sep hZF Rpred hRpred (cart hZF (cart hZF κ₀ κ₀) (cart hZF κ₀ κ₀))
  have hr_val : ∀ a₁ a₂ b₁ b₂, E a₁ κ₀ → E a₂ κ₀ → E b₁ κ₀ → E b₂ κ₀ →
      (val E r (pr hZF a₁ a₂) (pr hZF b₁ b₂) ↔ Glt a₁ a₂ b₁ b₂) := by
    intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2
    rw [val_iff hZF, hr]
    constructor
    · rintro ⟨_, p, q, hpq, a₁', a₂', b₁', b₂', _, _, _, _, hp1, hp2, hglt⟩
      obtain ⟨hp, hq⟩ := pair_inj hZF (pair_eq hZF hpq)
      obtain ⟨rfl, rfl⟩ := pair_inj hZF (hp.trans (pair_eq hZF hp1))
      obtain ⟨rfl, rfl⟩ := pair_inj hZF (hq.trans (pair_eq hZF hp2))
      exact hglt
    · intro hglt
      exact ⟨pr_mem_cart hZF (pr_mem_cart hZF ha1 ha2) (pr_mem_cart hZF hb1 hb2),
             pr hZF a₁ a₂, pr hZF b₁ b₂, pr_pair hZF _ _,
             a₁, a₂, b₁, b₂, ha1, ha2, hb1, hb2, pr_pair hZF a₁ a₂, pr_pair hZF b₁ b₂, hglt⟩
  have hbun_ord : ∀ a₁ a₂, E a₁ κ₀ → E a₂ κ₀ → ordinal E (bun hZF a₁ a₂) := fun a₁ a₂ ha1 ha2 =>
    ordinal_bun hZF (ordinal_mem hZF hκ0init.1 ha1) (ordinal_mem hZF hκ0init.1 ha2)
  have hwo : isWO E (cart hZF κ₀ κ₀) r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨p, q, hp, hq, rfl⟩ := (mem_cart hZF).mp ((hr t).mp ht).1
      exact ⟨p, q, hp, hq, pr_pair hZF p q⟩
    · intro p hp hpp
      obtain ⟨a₁, a₂, ha1, ha2, rfl⟩ := (mem_cart hZF).mp hp
      rcases (hr_val a₁ a₂ a₁ a₂ ha1 ha2 ha1 ha2).mp hpp with h | ⟨_, h | ⟨_, h⟩⟩
      · exact E_irrefl hZF _ h
      · exact E_irrefl hZF _ h
      · exact E_irrefl hZF _ h
    · intro p q s hp hq hs hpq hqs
      obtain ⟨a₁, a₂, ha1, ha2, rfl⟩ := (mem_cart hZF).mp hp
      obtain ⟨b₁, b₂, hb1, hb2, rfl⟩ := (mem_cart hZF).mp hq
      obtain ⟨c₁, c₂, hc1, hc2, rfl⟩ := (mem_cart hZF).mp hs
      rw [hr_val a₁ a₂ c₁ c₂ ha1 ha2 hc1 hc2]
      have h1 := (hr_val a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2).mp hpq
      have h2 := (hr_val b₁ b₂ c₁ c₂ hb1 hb2 hc1 hc2).mp hqs
      have hc_ord := hbun_ord c₁ c₂ hc1 hc2
      rcases h1 with h1 | ⟨he1, h1'⟩ <;> rcases h2 with h2 | ⟨he2, h2'⟩
      · exact Or.inl (hc_ord.1 _ h2 _ h1)
      · exact Or.inl (he2 ▸ h1)
      · exact Or.inl (he1.symm ▸ h2)
      · refine Or.inr ⟨he1.trans he2, ?_⟩
        rcases h1' with h1a | ⟨rfl, h1b⟩ <;> rcases h2' with h2a | ⟨rfl, h2b⟩
        · exact Or.inl (hκ0init.1.2.1 a₁ b₁ c₁ ha1 hb1 hc1 h1a h2a)
        · exact Or.inl h1a
        · exact Or.inl h2a
        · exact Or.inr ⟨rfl, hκ0init.1.2.1 a₂ b₂ c₂ ha2 hb2 hc2 h1b h2b⟩
    · intro p q hp hq
      obtain ⟨a₁, a₂, ha1, ha2, rfl⟩ := (mem_cart hZF).mp hp
      obtain ⟨b₁, b₂, hb1, hb2, rfl⟩ := (mem_cart hZF).mp hq
      rw [hr_val a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2, hr_val b₁ b₂ a₁ a₂ hb1 hb2 ha1 ha2]
      rcases ordinal_trichotomy hZF (hbun_ord a₁ a₂ ha1 ha2) (hbun_ord b₁ b₂ hb1 hb2) with h | he | h
      · exact Or.inl (Or.inl h)
      · rcases hκ0init.1.2.2 a₁ b₁ ha1 hb1 with h1 | rfl | h1
        · exact Or.inl (Or.inr ⟨he, Or.inl h1⟩)
        · rcases hκ0init.1.2.2 a₂ b₂ ha2 hb2 with h2 | rfl | h2
          · exact Or.inl (Or.inr ⟨he, Or.inr ⟨rfl, h2⟩⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨he.symm, Or.inr ⟨rfl, h2⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨he.symm, Or.inl h1⟩))
      · exact Or.inr (Or.inr (Or.inl h))
    · intro s hsub hne
      -- Take least max m₀, then least first coord a₀, then least second coord b₀!
      have hmax_mem : ∀ a₁ a₂, E a₁ κ₀ → E a₂ κ₀ → E (bun hZF a₁ a₂) κ₀ := by
        intro a₁ a₂ ha1 ha2
        rcases hκ0init.1.2.2 a₁ a₂ ha1 ha2 with h | rfl | h
        · have : bun hZF a₁ a₂ = a₂ := zf_ext hZF (fun z => by
            rw [mem_bun hZF]; exact ⟨fun hz => hz.elim (fun h1 => hκ0init.1.2.1 z a₁ a₂ (hκ0init.1.1 a₁ ha1 z h1) ha1 ha2 h1 h) id, Or.inr⟩)
          rwa [this]
        · have : bun hZF a₁ a₁ = a₁ := zf_ext hZF (fun z => by rw [mem_bun hZF, or_self])
          rwa [this]
        · have : bun hZF a₁ a₂ = a₁ := zf_ext hZF (fun z => by
            rw [mem_bun hZF]; exact ⟨fun hz => hz.elim id (fun h2 => hκ0init.1.2.1 z a₂ a₁ (hκ0init.1.1 a₂ ha2 z h2) ha2 ha1 h2 h), Or.inl⟩)
          rwa [this]
      let P0 : M → Prop := fun m => ∃ a₁, ∃ a₂, E (pr hZF a₁ a₂) s ∧ bun hZF a₁ a₂ = m
      have hP0 : Definable E 1 (fun v => P0 (v 0)) := by
        let IsBun : M → M → M → Prop := fun x y u => ∀ z, E z u ↔ E z x ∨ E z y
        have hIsBun : Definable E 3 (fun v => IsBun (v 0) (v 1) (v 2)) :=
          ((Definable.mem 3 2).biimp ((Definable.mem 3 0).or (Definable.mem 3 1))).all.iff
            (fun v => by simp [IsBun, Fin.snoc]; rfl)
        have hmem_pr : Definable E 3 (fun u => ∃ t, E t s ∧ pair E (u 1) (u 2) t) :=
          ((Definable.const_mem_r 3 s).and (def_pair.rel3 1 2 3)).ex.iff (fun u => by simp [Fin.snoc]; rfl)
        refine ((hmem_pr.and (hIsBun.rel3 1 2 0)).ex.ex.iff (fun v => ?_))
        simp only [P0, Fin.snoc]
        refine exists_congr fun a₁ => exists_congr fun a₂ => and_congr ?_ ?_
        · exact ⟨fun ⟨t, ht, hp⟩ => pair_eq hZF hp ▸ ht, fun h => ⟨pr hZF a₁ a₂, h, pr_pair hZF a₁ a₂⟩⟩
        · exact ⟨fun h => zf_ext hZF (fun z => (mem_bun hZF).trans (by simpa [Fin.snoc] using (h z).symm)), fun h z => by simpa [Fin.snoc, ← h] using (mem_bun hZF)⟩
      obtain ⟨p₀, hp0s⟩ := hne
      obtain ⟨x₀, y₀, hx0, hy0, rfl⟩ := (mem_cart hZF).mp (hsub p₀ hp0s)
      obtain ⟨m₀, ⟨_, ⟨a₀, b₀, _, _⟩, hm0min⟩, _⟩ :=
        ordinal_least_pred hZF P0 hP0 ⟨bun hZF x₀ y₀, hbun_ord x₀ y₀ hx0 hy0, x₀, y₀, hp0s, rfl⟩
      let P1 : M → Prop := fun a₁ => ∃ a₂, E (pr hZF a₁ a₂) s ∧ bun hZF a₁ a₂ = m₀
      have hP1 : Definable E 1 (fun v => P1 (v 0)) := by
        let IsBun : M → M → M → Prop := fun x y u => ∀ z, E z u ↔ E z x ∨ E z y
        have hIsBun : Definable E 3 (fun v => IsBun (v 0) (v 1) (v 2)) :=
          ((Definable.mem 3 2).biimp ((Definable.mem 3 0).or (Definable.mem 3 1))).all.iff
            (fun v => by simp [IsBun, Fin.snoc]; rfl)
        have hmem_pr : Definable E 2 (fun u => ∃ t, E t s ∧ pair E (u 0) (u 1) t) :=
          ((Definable.const_mem_r 2 s).and (def_pair.rel3 0 1 2)).ex.iff (fun u => by simp [Fin.snoc])
        have hbun_m0 : Definable E 2 (fun u => IsBun (u 0) (u 1) m₀) :=
          ((hIsBun.rel3 0 1 2).fixLast m₀).iff (fun u => by simp [Fin.snoc])
        refine ((hmem_pr.and hbun_m0).ex.iff (fun v => ?_))
        simp only [P1, Fin.snoc]
        refine exists_congr fun a₂ => and_congr ?_ ?_
        · exact ⟨fun ⟨t, ht, hp⟩ => pair_eq hZF hp ▸ ht, fun h => ⟨pr hZF (v 0) a₂, h, pr_pair hZF _ _⟩⟩
        · exact ⟨fun h => zf_ext hZF (fun z => (mem_bun hZF).trans (h z).symm), fun h z => h ▸ mem_bun hZF⟩
      obtain ⟨a₀', b₀', ha0', hb0', heq0⟩ := (mem_cart hZF).mp (hsub (pr hZF a₀ b₀) ‹E (pr hZF a₀ b₀) s›)
      obtain ⟨rfl, rfl⟩ := pair_inj hZF heq0
      obtain ⟨a₁, ⟨ha1ord, ⟨b₁, hab1s, hab1m⟩, ha1min⟩, _⟩ :=
        ordinal_least_pred hZF P1 hP1 ⟨a₀, ordinal_mem hZF hκ0init.1 ha0', b₀, ‹E (pr hZF a₀ b₀) s›, ‹bun hZF a₀ b₀ = m₀›⟩
      let P2 : M → Prop := fun b₂ => E (pr hZF a₁ b₂) s ∧ bun hZF a₁ b₂ = m₀
      have hP2 : Definable E 1 (fun v => P2 (v 0)) := by
        let IsBun : M → M → M → Prop := fun x y u => ∀ z, E z u ↔ E z x ∨ E z y
        have hIsBun : Definable E 3 (fun v => IsBun (v 0) (v 1) (v 2)) :=
          ((Definable.mem 3 2).biimp ((Definable.mem 3 0).or (Definable.mem 3 1))).all.iff
            (fun v => by simp [IsBun, Fin.snoc]; rfl)
        have hmem_pr : Definable E 1 (fun u => ∃ t, E t s ∧ pair E a₁ (u 0) t) :=
          ((Definable.const_mem_r 1 s).and (show Definable E 2 (fun w => pair E a₁ (w 0) (w 1)) from
            ((def_pair.rel3 2 0 1).fixLast a₁).iff (fun w => by simp [Fin.snoc]))).ex.iff
            (fun u => by simp [Fin.snoc])
        have hbun_m0 : Definable E 1 (fun u => IsBun a₁ (u 0) m₀) :=
          (((hIsBun.rel3 1 0 2).fixLast m₀).fixLast a₁).iff (fun u => by simp [Fin.snoc])
        refine (hmem_pr.and hbun_m0).iff (fun v => ?_)
        simp only [P2]
        refine and_congr ?_ ?_
        · exact ⟨fun ⟨t, ht, hp⟩ => pair_eq hZF hp ▸ ht, fun h => ⟨pr hZF a₁ (v 0), h, pr_pair hZF _ _⟩⟩
        · exact ⟨fun h => zf_ext hZF (fun z => (mem_bun hZF).trans (h z).symm), fun h z => h ▸ mem_bun hZF⟩
      obtain ⟨a₁', b₁', ha1', hb1', heq1⟩ := (mem_cart hZF).mp (hsub (pr hZF a₁ b₁) hab1s)
      obtain ⟨rfl, rfl⟩ := pair_inj hZF heq1
      obtain ⟨b₂, ⟨hb2ord, ⟨hab2s, hab2m⟩, hb2min⟩, _⟩ :=
        ordinal_least_pred hZF P2 hP2 ⟨b₁, ordinal_mem hZF hκ0init.1 hb1', hab1s, hab1m⟩
      refine ⟨pr hZF a₁ b₂, hab2s, fun q hqs hrq => ?_⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cart hZF).mp (hsub q hqs)
      obtain ⟨a₁'', b₂'', ha1'', hb2'', heq2⟩ := (mem_cart hZF).mp (hsub (pr hZF a₁ b₂) hab2s)
      obtain ⟨rfl, rfl⟩ := pair_inj hZF heq2
      rcases (hr_val x y a₁ b₂ hx hy ha1'' hb2'').mp hrq with hlt | ⟨heq, hlt | ⟨rfl, hlt⟩⟩
      · rw [hab2m] at hlt
        rcases hm0min (bun hZF x y) (hbun_ord x y hx hy) ⟨x, y, hqs, rfl⟩ with he | hlt'
        · exact E_irrefl hZF _ (he ▸ hlt)
        · exact E_asymm hZF hlt hlt'
      · rw [hab2m] at heq
        rcases ha1min x (ordinal_mem hZF hκ0init.1 hx) ⟨y, hqs, heq⟩ with he | hlt'
        · exact E_irrefl hZF _ (he ▸ hlt)
        · exact E_asymm hZF hlt hlt'
      · rw [hab2m] at heq
        rcases hb2min y (ordinal_mem hZF hκ0init.1 hy) ⟨hqs, heq⟩ with he | hlt'
        · exact E_irrefl hZF _ (he ▸ hlt)
        · exact E_asymm hZF hlt hlt'
  -- Now apply wo_iso_ordinal to (cart κ₀ κ₀, r)
  obtain ⟨τ, ⟨f, hf⟩, _⟩ := wo_iso_ordinal hZF hwo
  have hκ0τ : E κ₀ τ := by
    rcases ordinal_trichotomy hZF hκ0init.1 hf.1 with h | rfl | h
    · exact h
    · exfalso; apply hκ0no
      refine ⟨f, hf.2.1, hf.2.2.1, fun x₁ x₂ y h1 h2 => ?_⟩
      rcases hwo.2.2.2.1 x₁ x₂ (graph_val_dom hZF hf.2.1 h1) (graph_val_dom hZF hf.2.1 h2) with h | h | h
      · exact (E_irrefl hZF y ((hf.2.2.2.2 x₁ x₂ y y h1 h2).mp h)).elim
      · exact h
      · exact (E_irrefl hZF y ((hf.2.2.2.2 x₂ x₁ y y h2 h1).mp h)).elim
    · exfalso; apply hκ0no
      refine ⟨f, hf.2.1, fun x y hxy => hκ0init.1.1 τ h y (hf.2.2.1 x y hxy), fun x₁ x₂ y h1 h2 => ?_⟩
      rcases hwo.2.2.2.1 x₁ x₂ (graph_val_dom hZF hf.2.1 h1) (graph_val_dom hZF hf.2.1 h2) with h | h | h
      · exact (E_irrefl hZF y ((hf.2.2.2.2 x₁ x₂ y y h1 h2).mp h)).elim
      · exact h
      · exact (E_irrefl hZF y ((hf.2.2.2.2 x₂ x₁ y y h2 h1).mp h)).elim
  obtain ⟨p₀, hp0, hfp0⟩ := hf.2.2.2.1 κ₀ hκ0τ
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_cart hZF).mp hp0
  have hbun_κ0 : E (bun hZF a b) κ₀ := by
    rcases hκ0init.1.2.2 a b ha hb with h | rfl | h
    · have : bun hZF a b = b := zf_ext hZF (fun z => by
        rw [mem_bun hZF]; exact ⟨fun hz => hz.elim (fun h1 => hκ0init.1.2.1 z a b (hκ0init.1.1 a ha z h1) ha hb h1 h) id, Or.inr⟩)
      rwa [this]
    · have : bun hZF a a = a := zf_ext hZF (fun z => by rw [mem_bun hZF, or_self])
      rwa [this]
    · have : bun hZF a b = a := zf_ext hZF (fun z => by
        rw [mem_bun hZF]; exact ⟨fun hz => hz.elim id (fun h2 => hκ0init.1.2.1 z b a (hκ0init.1.1 b hb z h2) hb ha h2 h), Or.inl⟩)
      rwa [this]
  let μ := suc hZF (bun hZF a b)
  have hμκ0 : E μ κ₀ := isInitial_limit hZF hκ0init hκ0inf (bun hZF a b) hbun_κ0
  -- Invert f on κ₀ to get injects κ₀ (cart μ μ)
  have hf_inj : ∀ x₁ x₂ y, val E f x₁ y → val E f x₂ y → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    rcases hwo.2.2.2.1 x₁ x₂ (graph_val_dom hZF hf.2.1 h1) (graph_val_dom hZF hf.2.1 h2) with h | h | h
    · exact (E_irrefl hZF y ((hf.2.2.2.2 x₁ x₂ y y h1 h2).mp h)).elim
    · exact h
    · exact (E_irrefl hZF y ((hf.2.2.2.2 x₂ x₁ y y h2 h1).mp h)).elim
  let Finv : M → M → Prop := fun y x => val E f x y
  have hFinv : Definable E 2 (fun v => Finv (v 0) (v 1)) :=
    ((def_val.rel3 2 1 0).fixLast f).iff (fun v => by simp [Finv, Fin.snoc])
  obtain ⟨g, hgg, hvg⟩ := zf_repl_graph hZF Finv hFinv κ₀ (fun y hy => by
    obtain ⟨x, _, hxy⟩ := hf.2.2.2.1 y (hf.1.1 κ₀ hκ0τ y hy)
    exact ⟨x, hxy, fun x' hx'y => hf_inj x' x y hx'y hxy⟩)
  have hκ0_inj_μ : injects E κ₀ (cart hZF μ μ) := by
    refine ⟨g, hgg, ?_, ?_⟩
    · intro y q hgyq
      obtain ⟨hyκ0, hfqy⟩ := (hvg y q).mp hgyq
      have hq_cart := graph_val_dom hZF hf.2.1 hfqy
      obtain ⟨x₁, x₂, hx1, hx2, rfl⟩ := (mem_cart hZF).mp hq_cart
      have hrqp : val E r (pr hZF x₁ x₂) (pr hZF a b) := (hf.2.2.2.2 _ _ y κ₀ hfqy hfp0).mpr hyκ0
      have hglt := (hr_val x₁ x₂ a b hx1 hx2 ha hb).mp hrqp
      have hle : sub E (bun hZF x₁ x₂) (bun hZF a b) := by
        rcases hglt with h | ⟨he, _⟩
        · exact (hbun_ord a b ha hb).1 _ h
        · rw [he]; exact fun _ hz => hz
      have hmem_μ : ∀ z, E z κ₀ → sub E z (bun hZF a b) → E z μ := by
        intro z hzκ0 hzsub
        rw [mem_suc hZF]
        exact (ordinal_sub_iff hZF (ordinal_mem hZF hκ0init.1 hzκ0) (hbun_ord a b ha hb)).mp hzsub
      exact pr_mem_cart hZF
        (hmem_μ x₁ hx1 (fun z hz => hle z ((mem_bun hZF).mpr (Or.inl hz))))
        (hmem_μ x₂ hx2 (fun z hz => hle z ((mem_bun hZF).mpr (Or.inr hz))))
    · intro y₁ y₂ q h1 h2
      exact graph_val_uniq hZF hf.2.1 ((hvg y₁ q).mp h1).2 ((hvg y₂ q).mp h2).2
  -- Case split on whether μ ∈ ω or ω ⊆ μ
  have hμord := ordinal_mem hZF hκ0init.1 hμκ0
  rcases ordinal_trichotomy hZF hμord (ordinal_omega hZF) with hμω | heq | hωμ
  · obtain ⟨c, hcω, hc_inj⟩ := fin_cart_omega hZF hμω hμω
    exact hκ0init.2 c (hκ0inf c hcω) (injects_trans hZF hκ0_inj_μ hc_inj)
  · -- μ = ω: ω is an infinite initial ordinal < κ₀!
    have hω_lt_κ0 : E (omega hZF) κ₀ := heq ▸ hμκ0
    have hω_cart : injects E (cart hZF (omega hZF) (omega hZF)) (omega hZF) := by
      by_contra hno'
      rcases hκ0min (omega hZF) (ordinal_omega hZF) ⟨isInitial_omega hZF, fun _ h => h, hno'⟩ with he | hlt
      · exact E_irrefl hZF κ₀ (he ▸ hω_lt_κ0)
      · exact E_asymm hZF hω_lt_κ0 hlt
    rw [heq] at hκ0_inj_μ
    exact hκ0init.2 (omega hZF) hω_lt_κ0 (injects_trans hZF hκ0_inj_μ hω_cart)
  · -- ω ∈ μ: let ν be the least ordinal such that injects μ ν
    let Q : M → Prop := fun ν => injects E μ ν
    have hQ : Definable E 1 (fun v => Q (v 0)) :=
      ((def_injects.rel2 1 0).fixLast μ).iff (fun v => by simp [Q, Fin.snoc])
    obtain ⟨ν, ⟨hνord, hμν, hνmin⟩, _⟩ := ordinal_least_pred hZF Q hQ ⟨μ, hμord, injects_refl hZF μ⟩
    have hνinit : isInitial E ν := by
      refine ⟨hνord, fun β hβν hνβ => ?_⟩
      rcases hνmin β (ordinal_mem hZF hνord hβν) (injects_trans hZF hμν hνβ) with rfl | hlt
      · exact E_irrefl hZF ν hβν
      · exact E_asymm hZF hβν hlt
    have hνκ0 : E ν κ₀ := by
      rcases hνmin μ hμord (injects_refl hZF μ) with rfl | hlt
      · exact hμκ0
      · exact hκ0init.1.1 μ hμκ0 ν hlt
    have hωsubν : sub E (omega hZF) ν := by
      rcases ordinal_trichotomy hZF (ordinal_omega hZF) hνord with h | rfl | h
      · exact hνord.1 _ h
      · exact fun _ hx => hx
      · exfalso
        exact (isInitial_omega hZF).2 ν h (injects_trans hZF (injects_of_sub hZF (hμord.1 _ hωμ)) hμν)
    have hν_cart : injects E (cart hZF ν ν) ν := by
      by_contra hno'
      rcases hκ0min ν hνord ⟨hνinit, hωsubν, hno'⟩ with heq | hlt
      · exact E_irrefl hZF ν (heq ▸ hνκ0)
      · exact E_asymm hZF hνκ0 hlt
    -- Inject cart μ μ into cart ν ν using hμν
    have hcart_inj : injects E (cart hZF μ μ) (cart hZF ν ν) := by
      rcases hμν with ⟨e, hge, hre, hie⟩
      let R : M → M → Prop := fun p q =>
        ∃ x₁, ∃ x₂, ∃ y₁, ∃ y₂, pair E x₁ x₂ p ∧ val E e x₁ y₁ ∧ val E e x₂ y₂ ∧ pair E y₁ y₂ q
      have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
        have h1 : Definable E 6 (fun u => val E e (u 2) (u 4)) :=
          ((def_val.rel3 6 2 4).fixLast e).iff (fun u => by simp [Fin.snoc]; rfl)
        have h2 : Definable E 6 (fun u => val E e (u 3) (u 5)) :=
          ((def_val.rel3 6 3 5).fixLast e).iff (fun u => by simp [Fin.snoc]; rfl)
        exact ((def_pair.rel3 2 3 0).and (h1.and (h2.and (def_pair.rel3 4 5 1)))).ex.ex.ex.ex.iff
          (fun v => by simp [R, Fin.snoc])
      obtain ⟨h, hgh, hvh⟩ := zf_repl_graph hZF R hR (cart hZF μ μ) (fun p hp => by
        obtain ⟨x₁, x₂, hx1, hx2, rfl⟩ := (mem_cart hZF).mp hp
        obtain ⟨y₁, hy1, _⟩ := hge.1 x₁ hx1
        obtain ⟨y₂, hy2, _⟩ := hge.1 x₂ hx2
        refine ⟨pr hZF y₁ y₂, ⟨x₁, x₂, y₁, y₂, pr_pair hZF x₁ x₂, hy1, hy2, pr_pair hZF y₁ y₂⟩, ?_⟩
        rintro q ⟨x₁', x₂', y₁', y₂', hp', hy1', hy2', hq'⟩
        obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp')
        rw [pair_eq hZF hq', graph_val_uniq hZF hge hy1' hy1, graph_val_uniq hZF hge hy2' hy2])
      refine ⟨h, hgh, ?_, ?_⟩
      · intro p q hpq
        obtain ⟨_, x₁, x₂, y₁, y₂, _, hy1, hy2, hq⟩ := (hvh p q).mp hpq
        rw [pair_eq hZF hq]
        exact pr_mem_cart hZF (hre x₁ y₁ hy1) (hre x₂ y₂ hy2)
      · intro p₁ p₂ q h1 h2
        obtain ⟨_, x₁, x₂, y₁, y₂, hp1, hy1, hy2, hq1⟩ := (hvh p₁ q).mp h1
        obtain ⟨_, x₁', x₂', y₁', y₂', hp2, hy1', hy2', hq2⟩ := (hvh p₂ q).mp h2
        obtain ⟨rfl, rfl⟩ := pair_inj hZF ((pair_eq hZF hq1).symm.trans (pair_eq hZF hq2))
        rw [pair_eq hZF hp1, pair_eq hZF hp2, hie x₁ x₁' y₁ hy1 hy1', hie x₂ x₂' y₂ hy2 hy2']
    exact hκ0init.2 ν hνκ0 (injects_trans hZF hκ0_inj_μ (injects_trans hZF hcart_inj hν_cart))

end RecursionAndHessenberg


section Part1

variable {M : Type u} {E : M → M → Prop}

def wellOrderable (E : M → M → Prop) (a : M) : Prop :=
  ∃ δ, ordinal E δ ∧ injects E a δ

-- Helper: a subset of an ordinal with membership order is a strict well-order
lemma ordinal_sub_wo (hZF : modelsZF E) {α s : M} (hα : ordinal E α) (hsub : sub E s α) :
    ∃ r, isWO E s r ∧ ∀ x y, E x s → E y s → (val E r x y ↔ E x y) := by
  let P : M → Prop := fun t => ∃ x, ∃ y, pair E x y t ∧ E x y
  have hP : Definable E 1 (fun v => P (v 0)) :=
    ((def_pair.rel3 1 2 0).and (Definable.mem 1 2)).ex.ex.iff (fun v => by simp [P, Fin.snoc])
  obtain ⟨r, hr⟩ := zf_sep hZF P hP (cart hZF s s)
  have hr_val : ∀ x y, E x s → E y s → (val E r x y ↔ E x y) := by
    intro x y hx hy
    rw [val_iff hZF, hr]
    constructor
    · rintro ⟨_, x', y', hp, hxy⟩
      obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
      exact hxy
    · intro hxy
      exact ⟨pr_mem_cart hZF hx hy, x, y, pr_pair hZF x y, hxy⟩
  refine ⟨r, ⟨?_, ?_, ?_, ?_, ?_⟩, hr_val⟩
  · intro t ht
    obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cart hZF).mp ((hr t).mp ht).1
    exact ⟨x, y, hx, hy, pr_pair hZF x y⟩
  · intro x hx hxx; exact E_irrefl hZF x ((hr_val x x hx hx).mp hxx)
  · intro x y z hx hy hz hxy hyz
    exact (hr_val x z hx hz).mpr (hα.2.1 x y z (hsub x hx) (hsub y hy) (hsub z hz)
      ((hr_val x y hx hy).mp hxy) ((hr_val y z hy hz).mp hyz))
  · intro x y hx hy
    rcases hα.2.2 x y (hsub x hx) (hsub y hy) with h | h | h
    · exact Or.inl ((hr_val x y hx hy).mpr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hr_val y x hy hx).mpr h))
  · intro u hus hne
    obtain ⟨m, ⟨hmu, hmin⟩, _⟩ := ordinal_least hZF (fun x hx => ordinal_mem hZF hα (hsub x (hus x hx))) hne
    refine ⟨m, hmu, fun x hxu hrxm => ?_⟩
    have hxm := (hr_val x m (hus x hxu) (hus m hmu)).mp hrxm
    rcases hmin x hxu with rfl | hmx
    · exact E_irrefl hZF m hxm
    · exact E_asymm hZF hxm hmx

-- Helper: lexicographic well-ordering on cart α β for ordinals α, β
lemma cart_ordinal_wo (hZF : modelsZF E) {α β : M} (hα : ordinal E α) (hβ : ordinal E β) :
    ∃ r, isWO E (cart hZF α β) r := by
  let P : M → Prop := fun t => ∃ p, ∃ q, pair E p q t ∧
    ∃ a₁, ∃ b₁, ∃ a₂, ∃ b₂, pair E a₁ b₁ p ∧ pair E a₂ b₂ q ∧
      (E a₁ a₂ ∨ (a₁ = a₂ ∧ E b₁ b₂))
  have hP : Definable E 1 (fun v => P (v 0)) := by
    have inner : Definable E 7 (fun u => pair E (u 3) (u 4) (u 1) ∧ pair E (u 5) (u 6) (u 2) ∧
        (E (u 3) (u 5) ∨ (u 3 = u 5 ∧ E (u 4) (u 6)))) :=
      (def_pair.rel3 3 4 1).and ((def_pair.rel3 5 6 2).and
        ((Definable.mem 3 5).or ((Definable.eq 3 5).and (Definable.mem 4 6))))
    have outer : Definable E 3 (fun w => pair E (w 1) (w 2) (w 0) ∧
        ∃ a₁, ∃ b₁, ∃ a₂, ∃ b₂, pair E a₁ b₁ (w 1) ∧ pair E a₂ b₂ (w 2) ∧
          (E a₁ a₂ ∨ (a₁ = a₂ ∧ E b₁ b₂))) :=
      (def_pair.rel3 1 2 0).and (inner.ex.ex.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))
    exact outer.ex.ex.iff (fun v => by simp [P, Fin.snoc])
  obtain ⟨r, hr⟩ := zf_sep hZF P hP (cart hZF (cart hZF α β) (cart hZF α β))
  have hr_val : ∀ a₁ b₁ a₂ b₂, E a₁ α → E b₁ β → E a₂ α → E b₂ β →
      (val E r (pr hZF a₁ b₁) (pr hZF a₂ b₂) ↔ E a₁ a₂ ∨ (a₁ = a₂ ∧ E b₁ b₂)) := by
    intro a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2
    rw [val_iff hZF, hr]
    constructor
    · rintro ⟨_, p, q, hpq, a₁', b₁', a₂', b₂', hp1, hp2, hlt⟩
      obtain ⟨hp, hq⟩ := pair_inj hZF (pair_eq hZF hpq)
      obtain ⟨rfl, rfl⟩ := pair_inj hZF (hp.trans (pair_eq hZF hp1))
      obtain ⟨rfl, rfl⟩ := pair_inj hZF (hq.trans (pair_eq hZF hp2))
      exact hlt
    · intro hlt
      exact ⟨pr_mem_cart hZF (pr_mem_cart hZF ha1 hb1) (pr_mem_cart hZF ha2 hb2),
             pr hZF a₁ b₁, pr hZF a₂ b₂, pr_pair hZF _ _,
             a₁, b₁, a₂, b₂, pr_pair hZF a₁ b₁, pr_pair hZF a₂ b₂, hlt⟩
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, q, hp, hq, rfl⟩ := (mem_cart hZF).mp ((hr t).mp ht).1
    exact ⟨p, q, hp, hq, pr_pair hZF p q⟩
  · intro p hp hpp
    obtain ⟨a, b, ha, hb, rfl⟩ := (mem_cart hZF).mp hp
    rcases (hr_val a b a b ha hb ha hb).mp hpp with h | ⟨_, h⟩
    · exact E_irrefl hZF a h
    · exact E_irrefl hZF b h
  · intro p q s hp hq hs hpq hqs
    obtain ⟨a₁, b₁, ha1, hb1, rfl⟩ := (mem_cart hZF).mp hp
    obtain ⟨a₂, b₂, ha2, hb2, rfl⟩ := (mem_cart hZF).mp hq
    obtain ⟨a₃, b₃, ha3, hb3, rfl⟩ := (mem_cart hZF).mp hs
    rw [hr_val a₁ b₁ a₃ b₃ ha1 hb1 ha3 hb3]
    have h1 := (hr_val a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2).mp hpq
    have h2 := (hr_val a₂ b₂ a₃ b₃ ha2 hb2 ha3 hb3).mp hqs
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (hα.2.1 a₁ a₂ a₃ ha1 ha2 ha3 h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, hβ.2.1 b₁ b₂ b₃ hb1 hb2 hb3 h1 h2⟩
  · intro p q hp hq
    obtain ⟨a₁, b₁, ha1, hb1, rfl⟩ := (mem_cart hZF).mp hp
    obtain ⟨a₂, b₂, ha2, hb2, rfl⟩ := (mem_cart hZF).mp hq
    rw [hr_val a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2, hr_val a₂ b₂ a₁ b₁ ha2 hb2 ha1 hb1]
    rcases hα.2.2 a₁ a₂ ha1 ha2 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases hβ.2.2 b₁ b₂ hb1 hb2 with h2 | rfl | h2
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  · intro s hsub hne
    let P1 : M → Prop := fun a => ∃ b, E (pr hZF a b) s
    have hP1 : Definable E 1 (fun v => P1 (v 0)) := by
      have inner : Definable E 2 (fun u => ∃ t, E t s ∧ pair E (u 0) (u 1) t) :=
        ((Definable.const_mem_r 2 s).and (def_pair.rel3 0 1 2)).ex.iff (fun u => by simp [Fin.snoc])
      refine inner.ex.iff (fun v => ?_)
      simp only [P1, Fin.snoc]
      exact exists_congr fun b => ⟨fun ⟨t, ht, hp⟩ => pair_eq hZF hp ▸ ht, fun h => ⟨pr hZF (v 0) b, h, pr_pair hZF _ _⟩⟩
    obtain ⟨p₀, hp0s⟩ := hne
    obtain ⟨x₀, y₀, hx0, hy0, rfl⟩ := (mem_cart hZF).mp (hsub p₀ hp0s)
    obtain ⟨a₀, ⟨_, ⟨b₀, hab0s⟩, ha0min⟩, _⟩ :=
      ordinal_least_pred hZF P1 hP1 ⟨x₀, ordinal_mem hZF hα hx0, y₀, hp0s⟩
    let P2 : M → Prop := fun b => E (pr hZF a₀ b) s
    have hP2 : Definable E 1 (fun v => P2 (v 0)) := by
      have inner : Definable E 2 (fun w => E (w 1) s ∧ pair E a₀ (w 0) (w 1)) :=
        (Definable.const_mem_r 1 s).and
          (((def_pair.rel3 2 0 1).fixLast a₀).iff (fun w => by simp [Fin.snoc]))
      refine inner.ex.iff (fun v => ?_)
      simp only [P2, Fin.snoc]
      exact ⟨fun ⟨t, ht, hp⟩ => pair_eq hZF hp ▸ ht, fun h => ⟨pr hZF a₀ (v 0), h, pr_pair hZF _ _⟩⟩
    obtain ⟨a₀', b₀', ha0', hb0', heq0⟩ := (mem_cart hZF).mp (hsub (pr hZF a₀ b₀) hab0s)
    obtain ⟨rfl, rfl⟩ := pair_inj hZF heq0
    obtain ⟨b₁, ⟨_, hab1s, hb1min⟩, _⟩ :=
      ordinal_least_pred hZF P2 hP2 ⟨b₀, ordinal_mem hZF hβ hb0', hab0s⟩
    obtain ⟨a₀'', b₁'', ha0'', hb1'', heq1⟩ := (mem_cart hZF).mp (hsub (pr hZF a₀ b₁) hab1s)
    obtain ⟨rfl, rfl⟩ := pair_inj hZF heq1
    refine ⟨pr hZF a₀ b₁, hab1s, fun q hqs hrq => ?_⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cart hZF).mp (hsub q hqs)
    rcases (hr_val x y a₀ b₁ hx hy ha0'' hb1'').mp hrq with hlt | ⟨rfl, hlt⟩
    · rcases ha0min x (ordinal_mem hZF hα hx) ⟨y, hqs⟩ with he | hlt'
      · exact E_irrefl hZF x (he ▸ hlt)
      · exact E_asymm hZF hlt hlt'
    · rcases hb1min y (ordinal_mem hZF hβ hy) hqs with he | hlt'
      · exact E_irrefl hZF y (he ▸ hlt)
      · exact E_asymm hZF hlt hlt'

-- Core non-injection lemma: if A is not well-orderable, ξ < η are infinite initial ordinals ≥ ℵ(A),
-- then λ ⊔ (η × A) does not inject into λ ⊔ (ξ × A) for any ordinal λ.
lemma no_back_inj (hZF : modelsZF E) {A lam ξ η : M}
    (hnotwo : ¬ wellOrderable E A) (hlam : ordinal E lam)
    (hξinit : isInitial E ξ) (hξinf : sub E (omega hZF) ξ) (hξA : sub E (hartogs hZF A) ξ)
    (hηinit : isInitial E η) (hξη : E ξ η) :
    ¬ injects E (dsum hZF lam (cart hZF η A)) (dsum hZF lam (cart hZF ξ A)) := by
  rintro ⟨f, hgf, hrf, hif⟩
  have h01 : emp hZF ≠ suc hZF (emp hZF) := fun he => by
    have h0 : E (emp hZF) (suc hZF (emp hZF)) := (mem_suc hZF).mpr (Or.inr rfl)
    rw [← he] at h0; exact emp_spec hZF _ h0
  let Bpred : M → Prop := fun a => ∃ β, ∃ μ, E β η ∧ E μ lam ∧
    val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a)) (pr hZF (emp hZF) μ)
  have hBpred : Definable E 1 (fun v => Bpred (v 0)) := by
    have inner : Definable E 6 (fun u => E (u 1) η ∧ E (u 2) lam ∧
        pair E (u 1) (u 0) (u 3) ∧ pair E (suc hZF (emp hZF)) (u 3) (u 4) ∧
        pair E (emp hZF) (u 2) (u 5) ∧ val E f (u 4) (u 5)) :=
      (Definable.const_mem_r 1 η).and ((Definable.const_mem_r 2 lam).and
        ((def_pair.rel3 1 0 3).and
          ((((def_pair.rel3 6 3 4).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl)).and
           ((((def_pair.rel3 6 2 5).fixLast (emp hZF)).iff (fun u => by simp [Fin.snoc]; rfl)).and
            (((def_val.rel3 6 4 5).fixLast f).iff (fun u => by simp [Fin.snoc]; rfl))))))
    refine inner.ex.ex.ex.ex.ex.iff (fun v => ?_)
    simp only [Bpred, Fin.snoc]
    constructor
    · rintro ⟨β, μ, p1, p2, p3, hβ, hμ, hp1, hp2, hp3, hfv⟩
      rw [pair_eq hZF hp2, pair_eq hZF hp1, pair_eq hZF hp3] at hfv
      exact ⟨β, μ, hβ, hμ, hfv⟩
    · rintro ⟨β, μ, hβ, hμ, hfv⟩
      exact ⟨β, μ, pr hZF β (v 0), pr hZF (suc hZF (emp hZF)) (pr hZF β (v 0)), pr hZF (emp hZF) μ,
        hβ, hμ, pr_pair hZF _ _, pr_pair hZF _ _, pr_pair hZF _ _, hfv⟩
  -- Show there exists a₀ ∈ A with ¬ Bpred a₀
  have hex_a0 : ∃ a₀, E a₀ A ∧ ¬ Bpred a₀ := by
    by_contra hall
    push Not at hall
    -- Every a ∈ A satisfies Bpred a, so map a to least μ ∈ lam witnessing Bpred a -> injects A lam!
    let R : M → M → Prop := fun a μ =>
      E μ lam ∧ (∃ β, E β η ∧ val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a)) (pr hZF (emp hZF) μ)) ∧
      ∀ μ', E μ' μ → ¬ ∃ β, E β η ∧ val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a)) (pr hZF (emp hZF) μ')
    let Hit : M → M → Prop := fun a μ => ∃ β, E β η ∧
      val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a)) (pr hZF (emp hZF) μ)
    have hHit : Definable E 2 (fun v => Hit (v 0) (v 1)) := by
      have inner : Definable E 6 (fun u => E (u 2) η ∧
          pair E (u 2) (u 0) (u 3) ∧ pair E (suc hZF (emp hZF)) (u 3) (u 4) ∧
          pair E (emp hZF) (u 1) (u 5) ∧ val E f (u 4) (u 5)) :=
        (Definable.const_mem_r 2 η).and ((def_pair.rel3 2 0 3).and
          ((((def_pair.rel3 6 3 4).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl)).and
           ((((def_pair.rel3 6 1 5).fixLast (emp hZF)).iff (fun u => by simp [Fin.snoc]; rfl)).and
            (((def_val.rel3 6 4 5).fixLast f).iff (fun u => by simp [Fin.snoc]; rfl)))))
      refine inner.ex.ex.ex.ex.iff (fun v => ?_)
      simp only [Fin.snoc]
      constructor
      · rintro ⟨β, p1, p2, p3, hβ, hp1, hp2, hp3, hfv⟩
        rw [pair_eq hZF hp2, pair_eq hZF hp1, pair_eq hZF hp3] at hfv
        exact ⟨β, hβ, hfv⟩
      · rintro ⟨β, hβ, hfv⟩
        exact ⟨β, pr hZF β (v 0), pr hZF (suc hZF (emp hZF)) (pr hZF β (v 0)), pr hZF (emp hZF) (v 1),
          hβ, pr_pair hZF _ _, pr_pair hZF _ _, pr_pair hZF _ _, hfv⟩
    have hR : Definable E 2 (fun v => R (v 0) (v 1)) := by
      have hmin : Definable E 2 (fun v => ∀ μ', E μ' (v 1) →
          ¬ ∃ β, E β η ∧ val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β (v 0))) (pr hZF (emp hZF) μ')) :=
        ((Definable.mem 2 1).imp (hHit.rel2 0 2).not).all.iff (fun v => by simp [Hit, Fin.snoc])
      exact ((Definable.const_mem_r 1 lam).and (hHit.and hmin)).iff (fun v => by simp [R, Hit])
    have hRfun : ∀ a, E a A → ∃! μ, R a μ := by
      intro a haA
      obtain ⟨β₀, μ₀, hβ0, hμ0, hfv0⟩ := hall a haA
      let Qa : M → Prop := fun μ => ∃ β, E β η ∧ val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a)) (pr hZF (emp hZF) μ)
      have hQa : Definable E 1 (fun v => Qa (v 0)) :=
        ((hHit.rel2 1 0).fixLast a).iff (fun v => by simp [Qa, Hit, Fin.snoc])
      obtain ⟨μ, ⟨hμord, hQaμ, hμmin⟩, _⟩ :=
        ordinal_least_pred hZF Qa hQa ⟨μ₀, ordinal_mem hZF hlam hμ0, β₀, hβ0, hfv0⟩
      have hμlam : E μ lam := by
        rcases hμmin μ₀ (ordinal_mem hZF hlam hμ0) ⟨β₀, hβ0, hfv0⟩ with rfl | hlt
        · exact hμ0
        · exact hlam.1 μ₀ hμ0 μ hlt
      refine ⟨μ, ⟨hμlam, hQaμ, fun μ' hμ'μ hQa' => ?_⟩, ?_⟩
      · rcases hμmin μ' (ordinal_mem hZF hμord hμ'μ) hQa' with rfl | hlt
        · exact E_irrefl hZF μ hμ'μ
        · exact E_asymm hZF hμ'μ hlt
      · rintro μ' ⟨hμ'lam, hQa', hmin'⟩
        rcases hlam.2.2 μ μ' hμlam hμ'lam with h | h | h
        · exact (hmin' μ h hQaμ).elim
        · exact h.symm
        · exact (by
            rcases hμmin μ' (ordinal_mem hZF hlam hμ'lam) hQa' with rfl | hlt
            · exact E_irrefl hZF μ h
            · exact E_asymm hZF h hlt : False).elim
    obtain ⟨g, hgg, hvg⟩ := zf_repl_graph hZF R hR A hRfun
    apply hnotwo
    refine ⟨lam, hlam, g, hgg, ?_, ?_⟩
    · intro a μ haμ; exact ((hvg a μ).mp haμ).2.1
    · intro a₁ a₂ μ h1 h2
      obtain ⟨_, _, ⟨β₁, _, hf1⟩, _⟩ := (hvg a₁ μ).mp h1
      obtain ⟨_, _, ⟨β₂, _, hf2⟩, _⟩ := (hvg a₂ μ).mp h2
      have heq := hif _ _ _ hf1 hf2
      obtain ⟨_, hpr⟩ := pair_inj hZF heq
      exact (pair_inj hZF hpr).2
  obtain ⟨a₀, ha0A, ha0notB⟩ := hex_a0
  -- For every β ∈ η, f(1, (β, a₀)) = (1, (p β, q β)) with p β ∈ ξ, q β ∈ A
  have hmaps : ∀ β, E β η → ∃ δ a, E δ ξ ∧ E a A ∧
      val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a₀)) (pr hZF (suc hZF (emp hZF)) (pr hZF δ a)) := by
    intro β hβη
    have hdom : E (pr hZF (suc hZF (emp hZF)) (pr hZF β a₀)) (dsum hZF lam (cart hZF η A)) := by
      rw [dsum, mem_bun hZF]
      exact Or.inr (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) (pr_mem_cart hZF hβη ha0A))
    obtain ⟨y, hfy, _⟩ := hgf.1 _ hdom
    have hy := hrf _ y hfy
    rw [dsum, mem_bun hZF, mem_cart hZF, mem_cart hZF] at hy
    rcases hy with ⟨i, μ, hi, hμ, rfl⟩ | ⟨i, p, hi, hp, rfl⟩
    · rw [mem_sng hZF] at hi; subst hi
      exact (ha0notB ⟨β, μ, hβη, hμ, hfy⟩).elim
    · rw [mem_sng hZF] at hi; subst hi
      obtain ⟨δ, a, hδ, ha, rfl⟩ := (mem_cart hZF).mp hp
      exact ⟨δ, a, hδ, ha, hfy⟩
  -- Define Pval β δ := ∃ a, E a A ∧ val f (1, (β, a₀)) (1, (δ, a))
  let Pval : M → M → Prop := fun β δ => ∃ a, E a A ∧
    val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β a₀)) (pr hZF (suc hZF (emp hZF)) (pr hZF δ a))
  have hPval_def : Definable E 2 (fun v => Pval (v 0) (v 1)) := by
    have inner : Definable E 7 (fun u => E (u 2) A ∧
        pair E (u 0) a₀ (u 3) ∧ pair E (suc hZF (emp hZF)) (u 3) (u 4) ∧
        pair E (u 1) (u 2) (u 5) ∧ pair E (suc hZF (emp hZF)) (u 5) (u 6) ∧
        val E f (u 4) (u 6)) :=
      (Definable.const_mem_r 2 A).and
        ((((def_pair.rel3 0 7 3).fixLast a₀).iff (fun u => by simp [Fin.snoc]; rfl)).and
        ((((def_pair.rel3 7 3 4).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl)).and
        ((def_pair.rel3 1 2 5).and
        ((((def_pair.rel3 7 5 6).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl)).and
         (((def_val.rel3 7 4 6).fixLast f).iff (fun u => by simp [Fin.snoc]; rfl))))))
    refine inner.ex.ex.ex.ex.ex.iff (fun v => ?_)
    simp only [Pval, Fin.snoc]
    constructor
    · rintro ⟨a, p1, p2, p3, p4, ha, hp1, hp2, hp3, hp4, hfv⟩
      rw [pair_eq hZF hp2, pair_eq hZF hp1, pair_eq hZF hp4, pair_eq hZF hp3] at hfv
      exact ⟨a, ha, hfv⟩
    · rintro ⟨a, ha, hfv⟩
      exact ⟨a, pr hZF (v 0) a₀, pr hZF (suc hZF (emp hZF)) (pr hZF (v 0) a₀),
        pr hZF (v 1) a, pr hZF (suc hZF (emp hZF)) (pr hZF (v 1) a),
        ha, pr_pair hZF _ _, pr_pair hZF _ _, pr_pair hZF _ _, pr_pair hZF _ _, hfv⟩
  -- For each β ∈ η, let τ_β be the order-type of { β' ∈ β | Pval β' (p β) }
  let Fib : M → M → M → Prop := fun β δ s => ∀ β', E β' s ↔ E β' β ∧ Pval β' δ
  have hFib_def : Definable E 3 (fun v => Fib (v 0) (v 1) (v 2)) :=
    ((Definable.mem 3 2).biimp ((Definable.mem 3 0).and (hPval_def.rel2 3 1))).all.iff
      (fun v => by simp [Fib, Fin.snoc]; rfl)
  let MemR : M → M → Prop := fun s r => ∀ t, E t r ↔ ∃ x, ∃ y, E x s ∧ E y s ∧ pair E x y t ∧ E x y
  have hMemR_def : Definable E 2 (fun v => MemR (v 0) (v 1)) := by
    have inner : Definable E 5 (fun u => E (u 3) (u 0) ∧ E (u 4) (u 0) ∧ pair E (u 3) (u 4) (u 2) ∧ E (u 3) (u 4)) :=
      (Definable.mem 3 0).and ((Definable.mem 4 0).and ((def_pair.rel3 3 4 2).and (Definable.mem 3 4)))
    exact ((Definable.mem 2 1).biimp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
      (fun v => by simp [MemR, Fin.snoc])
  let Hrel : M → M → Prop := fun β z => ∃ δ, ∃ s, ∃ r, ∃ τ, ∃ g,
    E δ ξ ∧ Pval β δ ∧ Fib β δ s ∧ MemR s r ∧ isOrdIso E s r τ g ∧ pair E δ τ z
  have hHrel_def : Definable E 2 (fun v => Hrel (v 0) (v 1)) := by
    have inner : Definable E 7 (fun u => E (u 2) ξ ∧ Pval (u 0) (u 2) ∧ Fib (u 0) (u 2) (u 3) ∧
        MemR (u 3) (u 4) ∧ isOrdIso E (u 3) (u 4) (u 5) (u 6) ∧ pair E (u 2) (u 5) (u 1)) :=
      (Definable.const_mem_r 2 ξ).and ((hPval_def.rel2 0 2).and ((hFib_def.rel3 0 2 3).and
        ((hMemR_def.rel2 3 4).and ((def_isOrdIso.rel4 3 4 5 6).and (def_pair.rel3 2 5 1)))))
    exact inner.ex.ex.ex.ex.ex.iff (fun v => by simp [Hrel, Fin.snoc])
  have hPval_uniq : ∀ β δ₁ δ₂, Pval β δ₁ → Pval β δ₂ → δ₁ = δ₂ := by
    rintro β δ₁ δ₂ ⟨a₁, _, h1⟩ ⟨a₂, _, h2⟩
    have heq := graph_val_uniq hZF hgf h1 h2
    obtain ⟨_, hpr⟩ := pair_inj hZF heq
    exact (pair_inj hZF hpr).1
  have hHrel_fun : ∀ β, E β η → ∃! z, Hrel β z := by
    intro β hβη
    obtain ⟨δ, a, hδ, ha, hfv⟩ := hmaps β hβη
    have hPβδ : Pval β δ := ⟨a, ha, hfv⟩
    obtain ⟨s, hs⟩ := zf_sep hZF (fun β' => Pval β' δ)
      (((hPval_def.rel2 0 1).fixLast δ).iff (fun v => by simp [Fin.snoc])) β
    have hs_sub : sub E s η := fun β' hβ' => hηinit.1.1 β hβη β' ((hs β').mp hβ').1
    obtain ⟨r, hwo, hr_val⟩ := ordinal_sub_wo hZF hηinit.1 hs_sub
    have hMemR : MemR s r := by
      intro t
      constructor
      · intro ht
        obtain ⟨x, y, hx, hy, hp⟩ := hwo.1 t ht
        exact ⟨x, y, hx, hy, hp, (hr_val x y hx hy).mp ⟨t, ht, hp⟩⟩
      · rintro ⟨x, y, hx, hy, hp, hxy⟩
        rw [pair_eq hZF hp]
        exact (val_iff hZF).mp ((hr_val x y hx hy).mpr hxy)
    obtain ⟨τ, ⟨g, hg⟩, hτuniq⟩ := wo_iso_ordinal hZF hwo
    refine ⟨pr hZF δ τ, ⟨δ, s, r, τ, g, hδ, hPβδ, hs, hMemR, hg, pr_pair hZF δ τ⟩, ?_⟩
    rintro z ⟨δ', s', r', τ', g', _, hP', hs', hMemR', hg', hpz⟩
    have hδeq : δ' = δ := hPval_uniq β δ' δ hP' hPβδ
    subst hδeq
    have hseq : s' = s := zf_ext hZF (fun x => (hs' x).trans (hs x).symm)
    subst hseq
    have hreq : r' = r := zf_ext hZF (fun t => (hMemR' t).trans (hMemR t).symm)
    subst hreq
    have hτeq : τ' = τ := hτuniq τ' ⟨g', hg'⟩
    subst hτeq
    exact pair_eq hZF hpz
  obtain ⟨h, hgh, hvh⟩ := zf_repl_graph hZF Hrel hHrel_def η hHrel_fun
  have hη_inj_cart : injects E η (cart hZF ξ ξ) := by
    refine ⟨h, hgh, ?_, ?_⟩
    · intro β z hβz
      obtain ⟨hβη, δ, s, r, τ, g, hδ, _, hs, hMemR, hg, hpz⟩ := (hvh β z).mp hβz
      rw [pair_eq hZF hpz]
      -- Show τ ∈ hartogs A ⊆ ξ by injecting s into A via q!
      have hs_sub : sub E s η := fun β' hβ' => hηinit.1.1 β hβη β' ((hs β').mp hβ').1
      let Qrel : M → M → Prop := fun β' a =>
        val E f (pr hZF (suc hZF (emp hZF)) (pr hZF β' a₀)) (pr hZF (suc hZF (emp hZF)) (pr hZF δ a))
      have hQrel : Definable E 2 (fun v => Qrel (v 0) (v 1)) := by
        have inner : Definable E 6 (fun u =>
            pair E (u 0) a₀ (u 2) ∧ pair E (suc hZF (emp hZF)) (u 2) (u 3) ∧
            pair E δ (u 1) (u 4) ∧ pair E (suc hZF (emp hZF)) (u 4) (u 5) ∧
            val E f (u 3) (u 5)) :=
          (((def_pair.rel3 0 6 2).fixLast a₀).iff (fun u => by simp [Fin.snoc]; rfl)).and
          ((((def_pair.rel3 6 2 3).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl)).and
          ((((def_pair.rel3 6 1 4).fixLast δ).iff (fun u => by simp [Fin.snoc]; rfl)).and
          ((((def_pair.rel3 6 4 5).fixLast (suc hZF (emp hZF))).iff (fun u => by simp [Fin.snoc]; rfl)).and
           (((def_val.rel3 6 3 5).fixLast f).iff (fun u => by simp [Fin.snoc]; rfl)))))
        refine inner.ex.ex.ex.ex.iff (fun v => ?_)
        simp only [Qrel, Fin.snoc]
        constructor
        · rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, hfv⟩
          rw [pair_eq hZF hp2, pair_eq hZF hp1, pair_eq hZF hp4, pair_eq hZF hp3] at hfv
          exact hfv
        · intro hfv
          exact ⟨pr hZF (v 0) a₀, pr hZF (suc hZF (emp hZF)) (pr hZF (v 0) a₀),
            pr hZF δ (v 1), pr hZF (suc hZF (emp hZF)) (pr hZF δ (v 1)),
            pr_pair hZF _ _, pr_pair hZF _ _, pr_pair hZF _ _, pr_pair hZF _ _, hfv⟩
      obtain ⟨q, hgq, hvq⟩ := zf_repl_graph hZF Qrel hQrel s (fun β' hβ' => by
        obtain ⟨_, a, ha, hfv⟩ := (hs β').mp hβ'
        refine ⟨a, hfv, fun a' hfv' => ?_⟩
        have heq := graph_val_uniq hZF hgf hfv' hfv
        obtain ⟨_, hpr⟩ := pair_inj hZF heq
        exact (pair_inj hZF hpr).2)
      have hs_inj_A : injects E s A := by
        refine ⟨q, hgq, ?_, ?_⟩
        · intro β' a hβ'a
          obtain ⟨hβ's, hfv⟩ := (hvq β' a).mp hβ'a
          obtain ⟨_, a', ha', hfv'⟩ := (hs β').mp hβ's
          have heq := graph_val_uniq hZF hgf hfv hfv'
          obtain ⟨_, hpr⟩ := pair_inj hZF heq
          rwa [(pair_inj hZF hpr).2]
        · intro β₁ β₂ a h1 h2
          obtain ⟨_, hf1⟩ := (hvq β₁ a).mp h1
          obtain ⟨_, hf2⟩ := (hvq β₂ a).mp h2
          have heq := hif _ _ _ hf1 hf2
          obtain ⟨_, hpr⟩ := pair_inj hZF heq
          exact (pair_inj hZF hpr).1
      -- Invert g to get injects τ s
      have hτ_inj_s : injects E τ s := by
        let Ginv : M → M → Prop := fun y x => val E g x y
        have hGinv : Definable E 2 (fun v => Ginv (v 0) (v 1)) :=
          ((def_val.rel3 2 1 0).fixLast g).iff (fun v => by simp [Ginv, Fin.snoc])
        obtain ⟨r', hwo', hr'⟩ := ordinal_sub_wo hZF hηinit.1 hs_sub
        have hrr' : r = r' := zf_ext hZF (fun t => by
          rw [hMemR t]
          constructor
          · rintro ⟨x, y, hx, hy, hp, hxy⟩; rw [pair_eq hZF hp]; exact (val_iff hZF).mp ((hr' x y hx hy).mpr hxy)
          · intro ht; obtain ⟨x, y, hx, hy, hp⟩ := hwo'.1 t ht
            exact ⟨x, y, hx, hy, hp, (hr' x y hx hy).mp ⟨t, ht, hp⟩⟩)
        subst hrr'
        have hg_inj : ∀ x₁ x₂ y, val E g x₁ y → val E g x₂ y → x₁ = x₂ := by
          intro x₁ x₂ y h1 h2
          rcases hwo'.2.2.2.1 x₁ x₂ (graph_val_dom hZF hg.2.1 h1) (graph_val_dom hZF hg.2.1 h2) with hlt | heq | hlt
          · exact (E_irrefl hZF y ((hg.2.2.2.2 x₁ x₂ y y h1 h2).mp hlt)).elim
          · exact heq
          · exact (E_irrefl hZF y ((hg.2.2.2.2 x₂ x₁ y y h2 h1).mp hlt)).elim
        obtain ⟨gi, hggi, hvgi⟩ := zf_repl_graph hZF Ginv hGinv τ (fun y hy => by
          obtain ⟨x, _, hxy⟩ := hg.2.2.2.1 y hy
          exact ⟨x, hxy, fun x' hx' => hg_inj x' x y hx' hxy⟩)
        refine ⟨gi, hggi, fun y x hyx => graph_val_dom hZF hg.2.1 ((hvgi y x).mp hyx).2,
          fun y₁ y₂ x h1 h2 => graph_val_uniq hZF hg.2.1 ((hvgi y₁ x).mp h1).2 ((hvgi y₂ x).mp h2).2⟩
      have hτA : E τ (hartogs hZF A) := (mem_hartogs hZF).mpr ⟨hg.1, injects_trans hZF hτ_inj_s hs_inj_A⟩
      exact pr_mem_cart hZF hδ (hξA τ hτA)
    · -- Injectivity of h: if h(β₁) = h(β₂) = (δ, τ), then β₁ = β₂!
      intro β₁ β₂ z h1 h2
      obtain ⟨hβ1η, δ₁, s₁, r₁, τ₁, g₁, _, hP1, hs1, hMemR1, hg1, hpz1⟩ := (hvh β₁ z).mp h1
      obtain ⟨hβ2η, δ₂, s₂, r₂, τ₂, g₂, _, hP2, hs2, hMemR2, hg2, hpz2⟩ := (hvh β₂ z).mp h2
      obtain ⟨rfl, rfl⟩ := pair_inj hZF ((pair_eq hZF hpz1).symm.trans (pair_eq hZF hpz2))
      -- Helper: if β₁ ∈ β₂ and Pval β₁ δ₁, then τ₁ ∈ τ₂ (contradicting τ₁ = τ₂)!
      have hnotlt : ∀ u₁ u₂ su₁ ru₁ gu₁ su₂ ru₂ gu₂,
          E u₁ η → E u₂ η → E u₁ u₂ → Pval u₁ δ₁ →
          Fib u₁ δ₁ su₁ → MemR su₁ ru₁ → isOrdIso E su₁ ru₁ τ₁ gu₁ →
          Fib u₂ δ₁ su₂ → MemR su₂ ru₂ → isOrdIso E su₂ ru₂ τ₁ gu₂ → False := by
        intro u₁ u₂ su₁ ru₁ gu₁ su₂ ru₂ gu₂ hu1 hu2 hu12 hPu1 hsu1 hru1 hgu1 hsu2 hru2 hgu2
        have hu1_in_su2 : E u₁ su₂ := (hsu2 u₁).mpr ⟨hu12, hPu1⟩
        obtain ⟨γ, hgu2_u1, _⟩ := hgu2.2.1.1 u₁ hu1_in_su2
        have hγτ1 : E γ τ₁ := hgu2.2.2.1 u₁ γ hgu2_u1
        -- Restrict gu₂ to su₁ to get isOrdIso su₁ ru₁ γ g'
        have hsu1_sub_su2 : sub E su₁ su₂ := fun x hx => by
          obtain ⟨hxu1, hPx⟩ := (hsu1 x).mp hx
          exact (hsu2 x).mpr ⟨hηinit.1.2.1 x u₁ u₂ (hηinit.1.1 u₁ hu1 x hxu1) hu1 hu2 hxu1 hu12, hPx⟩
        let Rg : M → M → Prop := fun x y => val E gu₂ x y
        have hRg : Definable E 2 (fun v => Rg (v 0) (v 1)) :=
          ((def_val.rel3 2 0 1).fixLast gu₂).iff (fun v => by simp [Rg, Fin.snoc])
        obtain ⟨g', hgg', hvg'⟩ := zf_repl_graph hZF Rg hRg su₁ (fun x hx => hgu2.2.1.1 x (hsu1_sub_su2 x hx))
        have hg'_iso : isOrdIso E su₁ ru₁ γ g' := by
          refine ⟨ordinal_mem hZF hgu2.1 hγτ1, hgg', ?_, ?_, ?_⟩
          · intro x y hxy
            obtain ⟨hxsu1, hgu2xy⟩ := (hvg' x y).mp hxy
            have hxu1 : E x u₁ := ((hsu1 x).mp hxsu1).1
            have hrxu1 : val E ru₂ x u₁ := (val_iff hZF).mpr ((hru2 _).mpr ⟨x, u₁, hsu1_sub_su2 x hxsu1, hu1_in_su2, pr_pair hZF x u₁, hxu1⟩)
            exact (hgu2.2.2.2.2 x u₁ y γ hgu2xy hgu2_u1).mp hrxu1
          · intro y hyγ
            have hyτ1 : E y τ₁ := hgu2.1.1 γ hγτ1 y hyγ
            obtain ⟨x, hxsu2, hgu2xy⟩ := hgu2.2.2.2.1 y hyτ1
            have hrxu1 : val E ru₂ x u₁ := (hgu2.2.2.2.2 x u₁ y γ hgu2xy hgu2_u1).mpr hyγ
            obtain ⟨x', u₁', _, _, hp, hxu1⟩ := (hru2 _).mp ((val_iff hZF).mp hrxu1)
            obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
            have hxsu1 : E x su₁ := (hsu1 x).mpr ⟨hxu1, ((hsu2 x).mp hxsu2).2⟩
            exact ⟨x, hxsu1, (hvg' x y).mpr ⟨hxsu1, hgu2xy⟩⟩
          · intro x₁ x₂ y₁ y₂ h1 h2
            obtain ⟨hx1, hgu2_1⟩ := (hvg' x₁ y₁).mp h1
            obtain ⟨hx2, hgu2_2⟩ := (hvg' x₂ y₂).mp h2
            rw [← hgu2.2.2.2.2 x₁ x₂ y₁ y₂ hgu2_1 hgu2_2, val_iff hZF, val_iff hZF, hru1, hru2]
            constructor
            · rintro ⟨a, b, _, _, hp, hab⟩
              obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
              exact ⟨x₁, x₂, hsu1_sub_su2 x₁ hx1, hsu1_sub_su2 x₂ hx2, pr_pair hZF x₁ x₂, hab⟩
            · rintro ⟨a, b, _, _, hp, hab⟩
              obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp)
              exact ⟨x₁, x₂, hx1, hx2, pr_pair hZF x₁ x₂, hab⟩
        obtain ⟨r', hwo', hr'⟩ := ordinal_sub_wo hZF hηinit.1 (fun x hx => hηinit.1.1 u₁ hu1 x ((hsu1 x).mp hx).1)
        have hrr' : ru₁ = r' := zf_ext hZF (fun t => by
          rw [hru1 t]
          constructor
          · rintro ⟨x, y, hx, hy, hp, hxy⟩; rw [pair_eq hZF hp]; exact (val_iff hZF).mp ((hr' x y hx hy).mpr hxy)
          · intro ht; obtain ⟨x, y, hx, hy, hp⟩ := hwo'.1 t ht
            exact ⟨x, y, hx, hy, hp, (hr' x y hx hy).mp ⟨t, ht, hp⟩⟩)
        subst hrr'
        have hγeq : γ = τ₁ := (ordIso_uniq hZF hwo' hg'_iso hgu1).1
        exact E_irrefl hZF τ₁ (hγeq ▸ hγτ1)
      rcases hηinit.1.2.2 β₁ β₂ hβ1η hβ2η with hlt | heq | hlt
      · exact (hnotlt β₁ β₂ s₁ r₁ g₁ s₂ r₂ g₂ hβ1η hβ2η hlt hP1 hs1 hMemR1 hg1 hs2 hMemR2 hg2).elim
      · exact heq
      · exact (hnotlt β₂ β₁ s₂ r₂ g₂ s₁ r₁ g₁ hβ2η hβ1η hlt hP2 hs2 hMemR2 hg2 hs1 hMemR1 hg1).elim
  exact hηinit.2 ξ hξη (injects_trans hZF hη_inj_cart (hessenberg hZF hξinit hξinf))

-- Part 1 main theorem: restrictedTruss implies pow κ₀ is well-orderable for every ordinal κ₀
lemma restrictedTruss_imp_pow_wo (hZF : modelsZF E) (hT : restrictedTruss E)
    {κ₀ : M} (hκ0 : ordinal E κ₀) : wellOrderable E (pow hZF κ₀) := by
  by_contra hnotwo
  rcases hT with ⟨α, hα, hnochain⟩
  let A := pow hZF κ₀
  let θ := bun hZF (hartogs hZF A) (omega hZF)
  have hθinit : isInitial E θ :=
    isInitial_un hZF (fun z hz => by
      rw [mem_up hZF] at hz
      rcases hz with rfl | rfl
      · exact isInitial_hartogs hZF A
      · exact isInitial_omega hZF)
  have hθinf : sub E (omega hZF) θ := fun x hx => (mem_bun hZF).mpr (Or.inr hx)
  have hθA : sub E (hartogs hZF A) θ := fun x hx => (mem_bun hZF).mpr (Or.inl hx)
  -- Step relation for transfinite recursion of ξ : α → Ord
  let Gxi : M → M → Prop := fun f y =>
    ∀ x, E x y ↔ E x θ ∨ (ordinal E x ∧ ∃ δ, ∃ z, val E f δ z ∧ injects E x z)
  have hGxi_def : Definable E 2 (fun v => Gxi (v 0) (v 1)) := by
    have inner : Definable E 5 (fun u => val E (u 0) (u 3) (u 4) ∧ injects E (u 2) (u 4)) :=
      (def_val.rel3 0 3 4).and (def_injects.rel2 2 4)
    have h2 : Definable E 3 (fun w => ordinal E (w 2) ∧ ∃ δ, ∃ z, val E (w 0) δ z ∧ injects E (w 2) z) :=
      (def_ordinal.rel1 2).and (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))
    exact ((Definable.mem 2 1).biimp ((Definable.const_mem_r 2 θ).or h2)).all.iff
      (fun v => by simp [Gxi, Fin.snoc])
  have hGxi_fun : ∀ γ f, ordinal E γ → graph E f γ → ∃! y, Gxi f y := by
    intro γ f _ hgf
    let HR : M → M → Prop := fun δ h => ∃ z, val E f δ z ∧ ∀ x, E x h ↔ ordinal E x ∧ injects E x z
    have hHR : Definable E 2 (fun v => HR (v 0) (v 1)) := by
      have inner : Definable E 4 (fun u => E (u 3) (u 1) ↔ ordinal E (u 3) ∧ injects E (u 3) (u 2)) :=
        (Definable.mem 3 1).biimp ((def_ordinal.rel1 3).and (def_injects.rel2 3 2))
      have hv : Definable E 3 (fun w => val E f (w 0) (w 2)) :=
        ((def_val.rel3 3 0 2).fixLast f).iff (fun w => by simp [Fin.snoc]; rfl)
      exact (hv.and (inner.all.iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff (fun v => by simp [HR, Fin.snoc])
    obtain ⟨S, hS⟩ := zf_repl hZF HR hHR γ (fun δ hδ => by
      obtain ⟨z, hz, _⟩ := hgf.1 δ hδ
      refine ⟨hartogs hZF z, ⟨z, hz, fun x => mem_hartogs hZF⟩, ?_⟩
      rintro h' ⟨z', hz', hh'⟩
      have := graph_val_uniq hZF hgf hz' hz; subst this
      exact zf_ext hZF (fun x => (hh' x).trans (mem_hartogs hZF).symm))
    let y := bun hZF θ (un hZF S)
    have hy : Gxi f y := by
      intro x
      rw [mem_bun hZF, mem_un hZF]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨h, hhS, hxh⟩
        obtain ⟨δ, _, z, hz, hh⟩ := (hS h).mp hhS
        obtain ⟨hxord, hxinj⟩ := (hh x).mp hxh
        exact ⟨hxord, δ, z, hz, hxinj⟩
      · rintro ⟨hxord, δ, z, hz, hxinj⟩
        refine ⟨hartogs hZF z, (hS _).mpr ⟨δ, graph_val_dom hZF hgf hz, z, hz, fun _ => mem_hartogs hZF⟩,
          (mem_hartogs hZF).mpr ⟨hxord, hxinj⟩⟩
    exact ⟨y, hy, fun y' hy' => zf_ext hZF (fun x => (hy' x).trans (hy x).symm)⟩
  obtain ⟨ξ, hξatt, _⟩ := transfinite_rec hZF Gxi hGxi_def hGxi_fun hα
  -- Properties of ξ(γ) for γ ∈ α
  have hξ_prop : ∀ γ z, val E ξ γ z →
      isInitial E z ∧ sub E (omega hZF) z ∧ sub E (hartogs hZF A) z ∧
      ∀ δ w, E δ γ → val E ξ δ w → E w z := by
    intro γ z hγz
    obtain ⟨g, hrg, hGg⟩ := hξatt.2 γ z hγz
    have hγ := graph_val_dom hZF hξatt.1 hγz
    have hgg : graph E g γ := restrict_graph hZF hξatt.1 (hα.1 γ hγ) hrg
    have hz_eq_un : ∃ S, (∀ u, E u S → isInitial E u) ∧ ∀ x, E x z ↔ E x (un hZF S) := by
      let HR : M → M → Prop := fun δ h => ∃ w, val E g δ w ∧ ∀ x, E x h ↔ ordinal E x ∧ injects E x w
      have hHR : Definable E 2 (fun v => HR (v 0) (v 1)) := by
        have inner : Definable E 4 (fun u => E (u 3) (u 1) ↔ ordinal E (u 3) ∧ injects E (u 3) (u 2)) :=
          (Definable.mem 3 1).biimp ((def_ordinal.rel1 3).and (def_injects.rel2 3 2))
        have hv : Definable E 3 (fun w => val E g (w 0) (w 2)) :=
          ((def_val.rel3 3 0 2).fixLast g).iff (fun w => by simp [Fin.snoc]; rfl)
        exact (hv.and (inner.all.iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff (fun v => by simp [HR, Fin.snoc])
      obtain ⟨S₀, hS₀⟩ := zf_repl hZF HR hHR γ (fun δ hδ => by
        obtain ⟨w, hw, _⟩ := hgg.1 δ hδ
        refine ⟨hartogs hZF w, ⟨w, hw, fun _ => mem_hartogs hZF⟩, ?_⟩
        rintro h' ⟨w', hw', hh'⟩
        have := graph_val_uniq hZF hgg hw' hw; subst this
        exact zf_ext hZF (fun x => (hh' x).trans (mem_hartogs hZF).symm))
      refine ⟨bun hZF (sng hZF θ) S₀, ?_, ?_⟩
      · intro u hu
        rw [mem_bun hZF, mem_sng hZF] at hu
        rcases hu with rfl | huS
        · exact hθinit
        · obtain ⟨δ, _, w, _, hh⟩ := (hS₀ u).mp huS
          have : u = hartogs hZF w := zf_ext hZF (fun x => (hh x).trans (mem_hartogs hZF).symm)
          rw [this]; exact isInitial_hartogs hZF w
      · intro x
        rw [hGg x, mem_un hZF]
        constructor
        · rintro (hxθ | ⟨hxord, δ, w, hgw, hxinj⟩)
          · exact ⟨θ, (mem_bun hZF).mpr (Or.inl ((mem_sng hZF).mpr rfl)), hxθ⟩
          · exact ⟨hartogs hZF w, (mem_bun hZF).mpr (Or.inr ((hS₀ _).mpr ⟨δ, graph_val_dom hZF hgg hgw, w, hgw, fun _ => mem_hartogs hZF⟩)),
              (mem_hartogs hZF).mpr ⟨hxord, hxinj⟩⟩
        · rintro ⟨u, hu, hxu⟩
          rw [mem_bun hZF, mem_sng hZF] at hu
          rcases hu with rfl | huS
          · exact Or.inl hxu
          · obtain ⟨δ, _, w, hgw, hh⟩ := (hS₀ u).mp huS
            obtain ⟨hxord, hxinj⟩ := (hh x).mp hxu
            exact Or.inr ⟨hxord, δ, w, hgw, hxinj⟩
    obtain ⟨S, hSinit, hzS⟩ := hz_eq_un
    have hzeq : z = un hZF S := zf_ext hZF hzS
    have hzinit : isInitial E z := hzeq ▸ isInitial_un hZF hSinit
    refine ⟨hzinit, fun x hx => (hGg x).mpr (Or.inl (hθinf x hx)),
      fun x hx => (hGg x).mpr (Or.inl (hθA x hx)), fun δ w hδγ hδw => ?_⟩
    -- Need ordinal E w; we know w ∈ hartogs w, and hartogs w ⊆ z!
    have hδw_g : val E g δ w := (restrict_val hZF hrg).mpr ⟨hδγ, hδw⟩
    -- w is an ordinal because w = ξ(δ) satisfies Gxi(ξ ↾ δ, w)
    have hword : ordinal E w := by
      obtain ⟨g', hrg', hGg'⟩ := hξatt.2 δ w hδw
      -- By hGg', every element of w is an ordinal and w is transitive!
      have hel : ∀ x, E x w → ordinal E x := by
        intro x hx
        rcases (hGg' x).mp hx with hxθ | ⟨hxord, _⟩
        · exact ordinal_mem hZF hθinit.1 hxθ
        · exact hxord
      refine ⟨?_, fun x y u _ _ hu hxy hyu => (hel u hu).1 y hyu x hxy,
        fun x y hx hy => ordinal_trichotomy hZF (hel x hx) (hel y hy)⟩
      intro x hx y hy
      rcases (hGg' x).mp hx with hxθ | ⟨hxord, δ', w', hg'w', hxinj⟩
      · exact (hGg' y).mpr (Or.inl (hθinit.1.1 x hxθ y hy))
      · exact (hGg' y).mpr (Or.inr ⟨ordinal_mem hZF hxord hy, δ', w', hg'w',
          injects_trans hZF (injects_of_sub hZF (hxord.1 y hy)) hxinj⟩)
    exact (hGg w).mpr (Or.inr ⟨hword, δ, w, hδw_g, injects_refl hZF w⟩)
  -- σ = ⋃ { ξ(γ) | γ ∈ α }, τ = (ω ∪ σ) ∪ κ₀
  obtain ⟨ranXi, hranXi⟩ := zf_repl hZF (fun γ z => val E ξ γ z)
    (((def_val.rel3 2 0 1).fixLast ξ).iff (fun v => by simp [Fin.snoc])) α (fun γ hγ => hξatt.1.1 γ hγ)
  let σ := un hZF ranXi
  have hσord : ordinal E σ := ordinal_un hZF (fun z hz => by
    obtain ⟨γ, _, hγz⟩ := (hranXi z).mp hz
    exact (hξ_prop γ z hγz).1.1)
  let τ := bun hZF (bun hZF (omega hZF) σ) κ₀
  have hτord : ordinal E τ := ordinal_bun hZF (ordinal_bun hZF (ordinal_omega hZF) hσord) hκ0
  -- 3 = {0, 1, 2}
  let c0 := emp hZF
  let c1 := suc hZF c0
  let c2 := suc hZF c1
  let c3 := suc hZF c2
  have hc3ord : ordinal E c3 := ordinal_suc hZF (ordinal_suc hZF (ordinal_suc hZF (ordinal_emp hZF)))
  have hc0_in : E c0 c3 := (mem_suc hZF).mpr (Or.inl ((mem_suc hZF).mpr (Or.inl ((mem_suc hZF).mpr (Or.inr rfl)))))
  have hc1_in : E c1 c3 := (mem_suc hZF).mpr (Or.inl ((mem_suc hZF).mpr (Or.inr rfl)))
  have hc2_in : E c2 c3 := (mem_suc hZF).mpr (Or.inr rfl)
  have hc01 : c0 ≠ c1 := fun h => by
    have h0 : E c0 c1 := (mem_suc hZF).mpr (Or.inr rfl)
    rw [← h] at h0; exact emp_spec hZF _ h0
  have hc02 : c0 ≠ c2 := fun h => by
    have h0 : E c1 c2 := (mem_suc hZF).mpr (Or.inr rfl)
    rw [← h] at h0; exact emp_spec hZF _ h0
  have hc12 : c1 ≠ c2 := fun h => by
    have h0 : E c1 c2 := (mem_suc hZF).mpr (Or.inr rfl)
    rw [← h] at h0; exact E_irrefl hZF c1 h0
  have hc0_in_τ : E c0 τ := (mem_bun hZF).mpr (Or.inl ((mem_bun hZF).mpr (Or.inl (emp_mem_omega hZF))))
  have hc1_in_τ : E c1 τ := (mem_bun hZF).mpr (Or.inl ((mem_bun hZF).mpr (Or.inl (suc_mem_omega hZF (emp_mem_omega hZF)))))
  -- Well-order cart c3 τ and get ordinal lam with order-iso e : cart c3 τ ≃ lam
  obtain ⟨r3, hwo3⟩ := cart_ordinal_wo hZF hc3ord hτord
  obtain ⟨lam, ⟨e, he⟩, _⟩ := wo_iso_ordinal hZF hwo3
  have he_inj : ∀ p₁ p₂ y, val E e p₁ y → val E e p₂ y → p₁ = p₂ := by
    intro p₁ p₂ y h1 h2
    rcases hwo3.2.2.2.1 p₁ p₂ (graph_val_dom hZF he.2.1 h1) (graph_val_dom hZF he.2.1 h2) with h | h | h
    · exact (E_irrefl hZF y ((he.2.2.2.2 p₁ p₂ y y h1 h2).mp h)).elim
    · exact h
    · exact (E_irrefl hZF y ((he.2.2.2.2 p₂ p₁ y y h2 h1).mp h)).elim
  obtain ⟨e00, he00, _⟩ := he.2.1.1 (pr hZF c0 c0) (pr_mem_cart hZF hc0_in hc0_in_τ)
  obtain ⟨e01, he01, _⟩ := he.2.1.1 (pr hZF c0 c1) (pr_mem_cart hZF hc0_in hc1_in_τ)
  have he00_ne_e01 : e00 ≠ e01 := fun h => by
    have hp := he_inj _ _ _ he00 (h ▸ he01)
    exact hc01 (pair_inj hZF hp).2
  -- Helper: encoding of (δ, S) ∈ ξ_γ × A as a subset of lam
  let Enc : M → M → M → Prop := fun δ S t =>
    ∀ u, E u t ↔ u = e00 ∨ u = e01 ∨ val E e (pr hZF c1 δ) u ∨ ∃ ζ, E ζ S ∧ val E e (pr hZF c2 ζ) u
  have hEnc_def : Definable E 3 (fun v => Enc (v 0) (v 1) (v 2)) := by
    have h1 : Definable E 4 (fun w => val E e (pr hZF c1 (w 0)) (w 3)) := by
      have inner : Definable E 5 (fun u => pair E c1 (u 0) (u 4) ∧ val E e (u 4) (u 3)) :=
        (((def_pair.rel3 5 0 4).fixLast c1).iff (fun u => by simp [Fin.snoc]; rfl)).and
          (((def_val.rel3 5 4 3).fixLast e).iff (fun u => by simp [Fin.snoc]; rfl))
      refine inner.ex.iff (fun w => ?_)
      simp only [Fin.snoc]
      exact ⟨fun ⟨p, hp, hv⟩ => pair_eq hZF hp ▸ hv, fun hv => ⟨pr hZF c1 (w 0), pr_pair hZF _ _, hv⟩⟩
    have h2 : Definable E 4 (fun w => ∃ ζ, E ζ (w 1) ∧ val E e (pr hZF c2 ζ) (w 3)) := by
      have inner : Definable E 6 (fun u => E (u 4) (u 1) ∧ pair E c2 (u 4) (u 5) ∧ val E e (u 5) (u 3)) :=
        (Definable.mem 4 1).and
          ((((def_pair.rel3 6 4 5).fixLast c2).iff (fun u => by simp [Fin.snoc]; rfl)).and
           (((def_val.rel3 6 5 3).fixLast e).iff (fun u => by simp [Fin.snoc]; rfl)))
      refine inner.ex.ex.iff (fun w => ?_)
      simp only [Fin.snoc]
      exact ⟨fun ⟨ζ, p, hζ, hp, hv⟩ => ⟨ζ, hζ, pair_eq hZF hp ▸ hv⟩,
             fun ⟨ζ, hζ, hv⟩ => ⟨ζ, pr hZF c2 ζ, hζ, pr_pair hZF _ _, hv⟩⟩
    exact ((Definable.mem 3 2).biimp
      ((Definable.const_eq 3 e00).or ((Definable.const_eq 3 e01).or (h1.or h2)))).all.iff
      (fun v => by simp [Enc, Fin.snoc]; rfl)
  -- Define Aset z a := a = { {β} | β ∈ lam } ∪ { Enc(δ, S) | δ ∈ z, S ∈ A }
  let Aset : M → M → Prop := fun z a =>
    ∀ t, E t a ↔ (∃ β, E β lam ∧ upair E β β t) ∨ (∃ δ, ∃ S, E δ z ∧ E S A ∧ Enc δ S t)
  have hAset_def : Definable E 2 (fun v => Aset (v 0) (v 1)) := by
    have h1 : Definable E 3 (fun w => ∃ β, E β lam ∧ upair E β β (w 2)) :=
      ((Definable.const_mem_r 3 lam).and (def_upair.rel3 3 3 2)).ex.iff (fun w => by simp [Fin.snoc]; rfl)
    have h2 : Definable E 3 (fun w => ∃ δ, ∃ S, E δ (w 0) ∧ E S A ∧ Enc δ S (w 2)) :=
      ((Definable.mem 3 0).and ((Definable.const_mem_r 4 A).and (hEnc_def.rel3 3 4 2))).ex.ex.iff
        (fun w => by simp [Fin.snoc]; rfl)
    exact ((Definable.mem 2 1).biimp (h1.or h2)).all.iff (fun v => by simp [Aset, Fin.snoc])
  -- For any z ⊆ τ, there exists a unique a_z ⊆ pow lam with Aset z a_z, and a_z ↔ dsum lam (cart z A)
  have hAset_exists : ∀ z, sub E z τ → ∃ a, sub E a (pow hZF lam) ∧ Aset z a ∧
      injects E a (dsum hZF lam (cart hZF z A)) ∧ injects E (dsum hZF lam (cart hZF z A)) a := by
    intro z hzτ
    let Apred : M → Prop := fun t => (∃ β, E β lam ∧ upair E β β t) ∨ (∃ δ, ∃ S, E δ z ∧ E S A ∧ Enc δ S t)
    have hApred : Definable E 1 (fun v => Apred (v 0)) := by
      have h1 : Definable E 1 (fun v => ∃ β, E β lam ∧ upair E β β (v 0)) :=
        ((Definable.const_mem_r 1 lam).and (def_upair.rel3 1 1 0)).ex.iff (fun v => by simp [Fin.snoc])
      have h2 : Definable E 1 (fun v => ∃ δ, ∃ S, E δ z ∧ E S A ∧ Enc δ S (v 0)) :=
        ((Definable.const_mem_r 1 z).and ((Definable.const_mem_r 2 A).and (hEnc_def.rel3 1 2 0))).ex.ex.iff
          (fun v => by simp [Fin.snoc])
      exact (h1.or h2).iff (fun v => by simp [Apred])
    obtain ⟨a, ha⟩ := zf_sep hZF Apred hApred (pow hZF lam)
    have hAset_a : Aset z a := by
      intro t
      rw [ha t]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [mem_pow hZF]
      intro u hu
      rcases h with ⟨β, hβ, hup⟩ | ⟨δ, S, hδ, hS, henc⟩
      · rw [hup u, or_self] at hu; rwa [hu]
      · rcases (henc u).mp hu with rfl | rfl | h1 | ⟨ζ, _, h2⟩
        · exact he.2.2.1 _ _ he00
        · exact he.2.2.1 _ _ he01
        · exact he.2.2.1 _ _ h1
        · exact he.2.2.1 _ _ h2
    -- Disjointness: no Enc δ S t is a singleton {β}
    have hdisj : ∀ β δ S t, upair E β β t → Enc δ S t → False := by
      intro β δ S t hup henc
      have h0 : E e00 t := (henc e00).mpr (Or.inl rfl)
      have h1 : E e01 t := (henc e01).mpr (Or.inr (Or.inl rfl))
      rw [hup, or_self] at h0 h1
      exact he00_ne_e01 (h0.trans h1.symm)
    -- Injectivity of Enc: Enc δ₁ S₁ t ∧ Enc δ₂ S₂ t → δ₁ = δ₂ ∧ S₁ = S₂
    have henc_inj : ∀ δ₁ S₁ δ₂ S₂ t, E δ₁ z → E S₁ A → E δ₂ z → E S₂ A → Enc δ₁ S₁ t → Enc δ₂ S₂ t →
        δ₁ = δ₂ ∧ S₁ = S₂ := by
      intro δ₁ S₁ δ₂ S₂ t hδ1 hS1 hδ2 hS2 he1 he2
      obtain ⟨u1, hu1, _⟩ := he.2.1.1 (pr hZF c1 δ₁) (pr_mem_cart hZF hc1_in (hzτ δ₁ hδ1))
      have hu1_in : E u1 t := (he1 u1).mpr (Or.inr (Or.inr (Or.inl hu1)))
      have hδeq : δ₁ = δ₂ := by
        rcases (he2 u1).mp hu1_in with rfl | rfl | hu2 | ⟨ζ, _, hu2⟩
        · exact (hc12 (by have := he_inj _ _ _ hu1 he00; exact (hc01 (pair_inj hZF this).1.symm).elim)).elim
        · exact (hc01 (pair_inj hZF (he_inj _ _ _ hu1 he01)).1.symm).elim
        · exact (pair_inj hZF (he_inj _ _ _ hu1 hu2)).2
        · exact (hc12 (pair_inj hZF (he_inj _ _ _ hu1 hu2)).1).elim
      subst hδeq
      refine ⟨rfl, zf_ext hZF (fun ζ => ⟨?_, ?_⟩)⟩
      · intro hζ1
        have hζκ0 : E ζ κ₀ := (mem_pow hZF).mp hS1 ζ hζ1
        have hζτ : E ζ τ := (mem_bun hZF).mpr (Or.inr hζκ0)
        obtain ⟨u, hu, _⟩ := he.2.1.1 (pr hZF c2 ζ) (pr_mem_cart hZF hc2_in hζτ)
        have hu_in : E u t := (he1 u).mpr (Or.inr (Or.inr (Or.inr ⟨ζ, hζ1, hu⟩)))
        rcases (he2 u).mp hu_in with rfl | rfl | hu2 | ⟨ζ', hζ', hu2⟩
        · exact (hc02 (pair_inj hZF (he_inj _ _ _ hu he00)).1.symm).elim
        · exact (hc02 (pair_inj hZF (he_inj _ _ _ hu he01)).1.symm).elim
        · exact (hc12 (pair_inj hZF (he_inj _ _ _ hu hu2)).1.symm).elim
        · have : ζ = ζ' := (pair_inj hZF (he_inj _ _ _ hu hu2)).2
          rwa [this]
      · intro hζ2
        have hζκ0 : E ζ κ₀ := (mem_pow hZF).mp hS2 ζ hζ2
        have hζτ : E ζ τ := (mem_bun hZF).mpr (Or.inr hζκ0)
        obtain ⟨u, hu, _⟩ := he.2.1.1 (pr hZF c2 ζ) (pr_mem_cart hZF hc2_in hζτ)
        have hu_in : E u t := (he2 u).mpr (Or.inr (Or.inr (Or.inr ⟨ζ, hζ2, hu⟩)))
        rcases (he1 u).mp hu_in with rfl | rfl | hu1 | ⟨ζ', hζ', hu1⟩
        · exact (hc02 (pair_inj hZF (he_inj _ _ _ hu he00)).1.symm).elim
        · exact (hc02 (pair_inj hZF (he_inj _ _ _ hu he01)).1.symm).elim
        · exact (hc12 (pair_inj hZF (he_inj _ _ _ hu hu1)).1.symm).elim
        · have : ζ = ζ' := (pair_inj hZF (he_inj _ _ _ hu hu1)).2
          rwa [this]
    -- Existence of Enc δ S t for any δ ∈ z, S ∈ A
    have henc_ex : ∀ δ S, E δ z → E S A → ∃ t, Enc δ S t := by
      intro δ S hδ hS
      let Tpred : M → Prop := fun u => u = e00 ∨ u = e01 ∨ val E e (pr hZF c1 δ) u ∨ ∃ ζ, E ζ S ∧ val E e (pr hZF c2 ζ) u
      have hTpred : Definable E 1 (fun v => Tpred (v 0)) := by
        have h1 : Definable E 1 (fun v => val E e (pr hZF c1 δ) (v 0)) :=
          (((def_val.rel3 2 1 0).fixLast e).fixLast (pr hZF c1 δ)).iff (fun v => by simp [Fin.snoc])
        have h2 : Definable E 1 (fun v => ∃ ζ, E ζ S ∧ val E e (pr hZF c2 ζ) (v 0)) := by
          have inner : Definable E 3 (fun u => E (u 1) S ∧ pair E c2 (u 1) (u 2) ∧ val E e (u 2) (u 0)) :=
            (Definable.const_mem_r 1 S).and
              ((((def_pair.rel3 3 1 2).fixLast c2).iff (fun u => by simp [Fin.snoc]; rfl)).and
               (((def_val.rel3 3 2 0).fixLast e).iff (fun u => by simp [Fin.snoc]; rfl)))
          refine inner.ex.ex.iff (fun v => ?_)
          simp only [Fin.snoc]
          exact ⟨fun ⟨ζ, p, hζ, hp, hv⟩ => ⟨ζ, hζ, pair_eq hZF hp ▸ hv⟩,
                 fun ⟨ζ, hζ, hv⟩ => ⟨ζ, pr hZF c2 ζ, hζ, pr_pair hZF _ _, hv⟩⟩
        exact ((Definable.const_eq 0 e00).or ((Definable.const_eq 0 e01).or (h1.or h2))).iff (fun v => by simp [Tpred])
      obtain ⟨t, ht⟩ := zf_sep hZF Tpred hTpred lam
      refine ⟨t, fun u => (ht u).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
      rcases h with rfl | rfl | h1 | ⟨_, _, h2⟩
      · exact he.2.2.1 _ _ he00
      · exact he.2.2.1 _ _ he01
      · exact he.2.2.1 _ _ h1
      · exact he.2.2.1 _ _ h2
    -- Bijection between a and dsum lam (cart z A)
    let Bij : M → M → Prop := fun t w =>
      (∃ β, E β lam ∧ upair E β β t ∧ pair E c0 β w) ∨
      (∃ δ, ∃ S, E δ z ∧ E S A ∧ Enc δ S t ∧ ∃ p, pair E δ S p ∧ pair E c1 p w)
    have hBij_def : Definable E 2 (fun v => Bij (v 0) (v 1)) := by
      have h1 : Definable E 2 (fun v => ∃ β, E β lam ∧ upair E β β (v 0) ∧ pair E c0 β (v 1)) :=
        ((Definable.const_mem_r 2 lam).and ((def_upair.rel3 2 2 0).and
          (((def_pair.rel3 3 2 1).fixLast c0).iff (fun w => by simp [Fin.snoc]; rfl)))).ex.iff
          (fun v => by simp [Fin.snoc])
      have h2 : Definable E 2 (fun v => ∃ δ, ∃ S, ∃ p, E δ z ∧ E S A ∧ Enc δ S (v 0) ∧ pair E δ S p ∧ pair E c1 p (v 1)) :=
        ((Definable.const_mem_r 2 z).and ((Definable.const_mem_r 3 A).and ((hEnc_def.rel3 2 3 0).and
          ((def_pair.rel3 2 3 4).and
           (((def_pair.rel3 5 4 1).fixLast c1).iff (fun u => by simp [Fin.snoc]; rfl)))))).ex.ex.ex.iff
          (fun v => by simp [Fin.snoc])
      refine (h1.or h2).iff (fun v => ?_)
      simp only [Bij]
      refine or_congr_right ⟨fun ⟨δ, S, p, h1, h2, h3, h4, h5⟩ => ⟨δ, S, h1, h2, h3, p, h4, h5⟩,
        fun ⟨δ, S, h1, h2, h3, p, h4, h5⟩ => ⟨δ, S, p, h1, h2, h3, h4, h5⟩⟩
    have hBij_fwd : ∀ t, E t a → ∃! w, Bij t w := by
      intro t ht
      rcases (hAset_a t).mp ht with ⟨β, hβ, hup⟩ | ⟨δ, S, hδ, hS, henc⟩
      · refine ⟨pr hZF c0 β, Or.inl ⟨β, hβ, hup, pr_pair hZF c0 β⟩, ?_⟩
        rintro w (⟨β', _, hup', hpw⟩ | ⟨δ, S, _, _, henc, _⟩)
        · have : β' = β := by have := (hup β').mp ((hup' β').mpr (Or.inl rfl)); exact this.elim id id
          subst this; exact pair_eq hZF hpw
        · exact (hdisj β δ S t hup henc).elim
      · refine ⟨pr hZF c1 (pr hZF δ S), Or.inr ⟨δ, S, hδ, hS, henc, pr hZF δ S, pr_pair hZF δ S, pr_pair hZF _ _⟩, ?_⟩
        rintro w (⟨β, _, hup, _⟩ | ⟨δ', S', hδ', hS', henc', p', hp', hpw⟩)
        · exact (hdisj β δ S t hup henc).elim
        · obtain ⟨rfl, rfl⟩ := henc_inj δ' S' δ S t hδ' hS' hδ hS henc' henc
          rw [pair_eq hZF hpw, pair_eq hZF hp']
    have hBij_bwd : ∀ w, E w (dsum hZF lam (cart hZF z A)) → ∃! t, Bij t w := by
      intro w hw
      rw [dsum, mem_bun hZF, mem_cart hZF, mem_cart hZF] at hw
      rcases hw with ⟨i, β, hi, hβ, rfl⟩ | ⟨i, p, hi, hp, rfl⟩
      · rw [mem_sng hZF] at hi; subst hi
        refine ⟨sng hZF β, Or.inl ⟨β, hβ, fun _ => mem_up hZF, pr_pair hZF c0 β⟩, ?_⟩
        rintro t (⟨β', _, hup', hpw⟩ | ⟨_, _, _, _, _, _, _, hpw⟩)
        · obtain ⟨_, rfl⟩ := pair_inj hZF (pair_eq hZF hpw)
          exact zf_ext hZF (fun x => (hup' x).trans (mem_up hZF).symm)
        · exact (hc01 (pair_inj hZF (pair_eq hZF hpw)).1).elim
      · rw [mem_sng hZF] at hi; subst hi
        obtain ⟨δ, S, hδ, hS, rfl⟩ := (mem_cart hZF).mp hp
        obtain ⟨t, henc⟩ := henc_ex δ S hδ hS
        refine ⟨t, Or.inr ⟨δ, S, hδ, hS, henc, pr hZF δ S, pr_pair hZF δ S, pr_pair hZF _ _⟩, ?_⟩
        rintro t' (⟨_, _, _, hpw⟩ | ⟨δ', S', _, _, henc', p', hp', hpw⟩)
        · exact (hc01 (pair_inj hZF (pair_eq hZF hpw)).1.symm).elim
        · obtain ⟨_, hp_eq⟩ := pair_inj hZF (pair_eq hZF hpw)
          obtain ⟨rfl, rfl⟩ := pair_inj hZF (hp_eq.trans (pair_eq hZF hp'))
          exact zf_ext hZF (fun u => (henc' u).trans (henc u).symm)
    obtain ⟨f1, hgf1, hvf1⟩ := zf_repl_graph hZF Bij hBij_def a hBij_fwd
    obtain ⟨f2, hgf2, hvf2⟩ := zf_repl_graph hZF (fun w t => Bij t w) (hBij_def.rel2 1 0) (dsum hZF lam (cart hZF z A)) hBij_bwd
    refine ⟨a, fun t ht => ((ha t).mp ht).1, hAset_a, ⟨f1, hgf1, ?_, ?_⟩, ⟨f2, hgf2, ?_, ?_⟩⟩
    · intro t w htw
      obtain ⟨_, ⟨β, hβ, _, hpw⟩ | ⟨δ, S, hδ, hS, _, p, hp, hpw⟩⟩ := (hvf1 t w).mp htw
      · rw [pair_eq hZF hpw, dsum, mem_bun hZF]
        exact Or.inl (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) hβ)
      · rw [pair_eq hZF hpw, pair_eq hZF hp, dsum, mem_bun hZF]
        exact Or.inr (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) (pr_mem_cart hZF hδ hS))
    · intro t₁ t₂ w h1 h2
      obtain ⟨ht1, hb1⟩ := (hvf1 t₁ w).mp h1
      obtain ⟨ht2, hb2⟩ := (hvf1 t₂ w).mp h2
      have hw : E w (dsum hZF lam (cart hZF z A)) := by
        rcases hb1 with ⟨β, hβ, _, hpw⟩ | ⟨δ, S, hδ, hS, _, p, hp, hpw⟩
        · rw [pair_eq hZF hpw, dsum, mem_bun hZF]; exact Or.inl (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) hβ)
        · rw [pair_eq hZF hpw, pair_eq hZF hp, dsum, mem_bun hZF]
          exact Or.inr (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) (pr_mem_cart hZF hδ hS))
      obtain ⟨t, _, huniq⟩ := hBij_bwd w hw
      exact (huniq t₁ hb1).trans (huniq t₂ hb2).symm
    · intro w t hwt
      obtain ⟨_, ⟨β, hβ, hup, _⟩ | ⟨δ, S, hδ, hS, henc, _⟩⟩ := (hvf2 w t).mp hwt
      · exact (hAset_a t).mpr (Or.inl ⟨β, hβ, hup⟩)
      · exact (hAset_a t).mpr (Or.inr ⟨δ, S, hδ, hS, henc⟩)
    · intro w₁ w₂ t h1 h2
      obtain ⟨_, hb1⟩ := (hvf2 w₁ t).mp h1
      obtain ⟨_, hb2⟩ := (hvf2 w₂ t).mp h2
      have ht : E t a := by
        rcases hb1 with ⟨β, hβ, hup, _⟩ | ⟨δ, S, hδ, hS, henc, _⟩
        · exact (hAset_a t).mpr (Or.inl ⟨β, hβ, hup⟩)
        · exact (hAset_a t).mpr (Or.inr ⟨δ, S, hδ, hS, henc⟩)
      obtain ⟨w, _, huniq⟩ := hBij_fwd t ht
      exact (huniq w₁ hb1).trans (huniq w₂ hb2).symm
  -- Build the chain F : α → cardCode (pow lam)
  let pLam := pow hZF lam
  let ChainR : M → M → Prop := fun γ c => ∃ z, ∃ a, val E ξ γ z ∧ Aset z a ∧
    ∀ x, E x c ↔ sub E x pLam ∧ injects E a x ∧ injects E x a
  have hChainR_def : Definable E 2 (fun v => ChainR (v 0) (v 1)) := by
    have hcard : Definable E 4 (fun w => ∀ x, E x (w 1) ↔ sub E x pLam ∧ injects E (w 3) x ∧ injects E x (w 3)) :=
      ((Definable.mem 4 1).biimp
        ((((def_sub.rel2 4 5).fixLast pLam).iff (fun u => by simp [Fin.snoc]; rfl)).and
          ((def_injects.rel2 3 4).and (def_injects.rel2 4 3)))).all.iff (fun w => by simp [Fin.snoc]; rfl)
    have hxi : Definable E 4 (fun w => val E ξ (w 0) (w 2)) :=
      ((def_val.rel3 4 0 2).fixLast ξ).iff (fun w => by simp [Fin.snoc]; rfl)
    exact (hxi.and ((hAset_def.rel2 2 3).and hcard)).ex.ex.iff (fun v => by simp [ChainR, Fin.snoc])
  have hChainR_fun : ∀ γ, E γ α → ∃! c, ChainR γ c := by
    intro γ hγ
    obtain ⟨z, hγz, _⟩ := hξatt.1.1 γ hγ
    have hzτ : sub E z τ := fun u hu =>
      (mem_bun hZF).mpr (Or.inl ((mem_bun hZF).mpr (Or.inr ((mem_un hZF).mpr ⟨z, (hranXi z).mpr ⟨γ, hγ, hγz⟩, hu⟩))))
    obtain ⟨a, ha_sub, hAset_a, _, _⟩ := hAset_exists z hzτ
    let Cpred : M → Prop := fun x => injects E a x ∧ injects E x a
    have hCpred : Definable E 1 (fun v => Cpred (v 0)) :=
      (((def_injects.rel2 1 0).fixLast a).iff (fun v => by simp [Fin.snoc])).and
        (((def_injects.rel2 0 1).fixLast a).iff (fun v => by simp [Fin.snoc]))
    obtain ⟨c, hc⟩ := zf_sep hZF Cpred hCpred (pow hZF pLam)
    have hc_spec : ∀ x, E x c ↔ sub E x pLam ∧ injects E a x ∧ injects E x a := fun x => by
      rw [hc x, mem_pow hZF]
    refine ⟨c, ⟨z, a, hγz, hAset_a, hc_spec⟩, ?_⟩
    rintro c' ⟨z', a', hγz', hAset_a', hc'⟩
    have := graph_val_uniq hZF hξatt.1 hγz' hγz; subst this
    have haeq : a' = a := zf_ext hZF (fun t => (hAset_a' t).trans (hAset_a t).symm)
    subst haeq
    exact zf_ext hZF (fun x => (hc' x).trans (hc_spec x).symm)
  obtain ⟨F, hGF, hVF⟩ := zf_repl_graph hZF ChainR hChainR_def α hChainR_fun
  -- Verify chain E α lam pLam F!
  apply hnochain lam pLam he.1 (fun _ => mem_pow hZF)
  refine ⟨F, hGF, ?_, ?_⟩
  · intro γ c hγc
    obtain ⟨hγα, z, a, hγz, hAset_a, hc_spec⟩ := (hVF γ c).mp hγc
    have hzτ : sub E z τ := fun u hu =>
      (mem_bun hZF).mpr (Or.inl ((mem_bun hZF).mpr (Or.inr ((mem_un hZF).mpr ⟨z, (hranXi z).mpr ⟨γ, hγα, hγz⟩, hu⟩))))
    obtain ⟨a', ha'_sub, hAset_a', _, hds_a'⟩ := hAset_exists z hzτ
    have haeq : a = a' := zf_ext hZF (fun t => (hAset_a t).trans (hAset_a' t).symm)
    subst haeq
    refine ⟨⟨a, ha'_sub, hc_spec⟩, fun x hxc => ?_⟩
    have hax : injects E a x := ((hc_spec x).mp hxc).2.1
    -- lam injects into dsum lam (cart z A)
    have hlam_dsum : injects E lam (dsum hZF lam (cart hZF z A)) := by
      obtain ⟨g, hgg, hvg⟩ := zf_repl_graph hZF (fun β w => pair E c0 β w)
        (((def_pair.rel3 2 0 1).fixLast c0).iff (fun v => by simp [Fin.snoc])) lam
        (fun β _ => ⟨pr hZF c0 β, pr_pair hZF c0 β, fun _ h => pair_eq hZF h⟩)
      refine ⟨g, hgg, ?_, ?_⟩
      · intro β w hβw
        obtain ⟨hβ, hp⟩ := (hvg β w).mp hβw
        rw [pair_eq hZF hp, dsum, mem_bun hZF]
        exact Or.inl (pr_mem_cart hZF ((mem_sng hZF).mpr rfl) hβ)
      · intro β₁ β₂ w h1 h2
        obtain ⟨_, hp1⟩ := (hvg β₁ w).mp h1
        obtain ⟨_, hp2⟩ := (hvg β₂ w).mp h2
        exact (pair_inj hZF ((pair_eq hZF hp1).symm.trans (pair_eq hZF hp2))).2
    exact injects_trans hZF hlam_dsum (injects_trans hZF hds_a' hax)
  · intro γ η c d x y hγη hγc hηd hxc hyd
    obtain ⟨hγα, z₁, a₁, hγz1, hAset1, hc1⟩ := (hVF γ c).mp hγc
    obtain ⟨hηα, z₂, a₂, hηz2, hAset2, hc2⟩ := (hVF η d).mp hηd
    have hz1τ : sub E z₁ τ := fun u hu =>
      (mem_bun hZF).mpr (Or.inl ((mem_bun hZF).mpr (Or.inr ((mem_un hZF).mpr ⟨z₁, (hranXi z₁).mpr ⟨γ, hγα, hγz1⟩, hu⟩))))
    have hz2τ : sub E z₂ τ := fun u hu =>
      (mem_bun hZF).mpr (Or.inl ((mem_bun hZF).mpr (Or.inr ((mem_un hZF).mpr ⟨z₂, (hranXi z₂).mpr ⟨η, hηα, hηz2⟩, hu⟩))))
    obtain ⟨a₁', _, hAset1', ha1_ds, hds_a1⟩ := hAset_exists z₁ hz1τ
    obtain ⟨a₂', _, hAset2', ha2_ds, hds_a2⟩ := hAset_exists z₂ hz2τ
    have he1 : a₁ = a₁' := zf_ext hZF (fun t => (hAset1 t).trans (hAset1' t).symm)
    have he2 : a₂ = a₂' := zf_ext hZF (fun t => (hAset2 t).trans (hAset2' t).symm)
    subst he1; subst he2
    obtain ⟨hz1init, hz1inf, hz1A, _⟩ := hξ_prop γ z₁ hγz1
    obtain ⟨hz2init, _, _, hz2mono⟩ := hξ_prop η z₂ hηz2
    have hz12 : E z₁ z₂ := hz2mono γ z₁ hγη hγz1
    have hz1_sub_z2 : sub E z₁ z₂ := hz2init.1.1 z₁ hz12
    have hds_sub : sub E (dsum hZF lam (cart hZF z₁ A)) (dsum hZF lam (cart hZF z₂ A)) := by
      intro t ht
      rw [dsum, mem_bun hZF] at ht ⊢
      rcases ht with h1 | h2
      · exact Or.inl h1
      · obtain ⟨i, p, hi, hp, rfl⟩ := (mem_cart hZF).mp h2
        obtain ⟨u, v, hu, hv, rfl⟩ := (mem_cart hZF).mp hp
        exact Or.inr (pr_mem_cart hZF hi (pr_mem_cart hZF (hz1_sub_z2 u hu) hv))
    have hxa1 : injects E x a₁ := ((hc1 x).mp hxc).2.2
    have ha1x : injects E a₁ x := ((hc1 x).mp hxc).2.1
    have hya2 : injects E y a₂ := ((hc2 y).mp hyd).2.2
    have ha2y : injects E a₂ y := ((hc2 y).mp hyd).2.1
    refine ⟨injects_trans hZF hxa1 (injects_trans hZF ha1_ds (injects_trans hZF (injects_of_sub hZF hds_sub)
      (injects_trans hZF hds_a2 ha2y))), ?_⟩
    intro hyx
    have hback := injects_trans hZF hds_a2 (injects_trans hZF ha2y (injects_trans hZF hyx
      (injects_trans hZF hxa1 ha1_ds)))
    exact no_back_inj hZF hnotwo he.1 hz1init hz1inf hz1A hz2init hz12 hback

end Part1


section Part2

variable {M : Type u} {E : M → M → Prop}

-- Cumulative hierarchy V_α via transfinite recursion
def GV (E : M → M → Prop) (f y : M) : Prop :=
  ∀ x, E x y ↔ ∃ δ, ∃ z, val E f δ z ∧ sub E x z

lemma def_GV : Definable E 2 (fun v => GV E (v 0) (v 1)) := by
  have inner : Definable E 5 (fun u => val E (u 0) (u 3) (u 4) ∧ sub E (u 2) (u 4)) :=
    (def_val.rel3 0 3 4).and (def_sub.rel2 2 4)
  exact ((Definable.mem 2 1).biimp (inner.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
    (fun v => by simp [GV, Fin.snoc])

lemma GV_fun (hZF : modelsZF E) : ∀ γ f, ordinal E γ → graph E f γ → ∃! y, GV E f y := by
  intro γ f _ hgf
  let PR : M → M → Prop := fun δ p => ∃ z, val E f δ z ∧ powers E z p
  have hPR : Definable E 2 (fun v => PR (v 0) (v 1)) :=
    ((((def_val.rel3 3 0 2).fixLast f).iff (fun w => by simp [Fin.snoc]; rfl)).and
      (def_powers.rel2 2 1)).ex.iff (fun v => by simp [PR, Fin.snoc])
  obtain ⟨S, hS⟩ := zf_repl hZF PR hPR γ (fun δ hδ => by
    obtain ⟨z, hz, _⟩ := hgf.1 δ hδ
    refine ⟨pow hZF z, ⟨z, hz, fun _ => mem_pow hZF⟩, ?_⟩
    rintro p' ⟨z', hz', hp'⟩
    have := graph_val_uniq hZF hgf hz' hz; subst this
    exact zf_ext hZF (fun x => (hp' x).trans (mem_pow hZF).symm))
  let y := un hZF S
  have hy : GV E f y := by
    intro x
    rw [mem_un hZF]
    constructor
    · rintro ⟨p, hpS, hxp⟩
      obtain ⟨δ, _, z, hz, hp⟩ := (hS p).mp hpS
      exact ⟨δ, z, hz, (hp x).mp hxp⟩
    · rintro ⟨δ, z, hz, hxz⟩
      exact ⟨pow hZF z, (hS _).mpr ⟨δ, graph_val_dom hZF hgf hz, z, hz, fun _ => mem_pow hZF⟩,
        (mem_pow hZF).mpr hxz⟩
  exact ⟨y, hy, fun y' hy' => zf_ext hZF (fun x => (hy' x).trans (hy x).symm)⟩

def isV (E : M → M → Prop) (α v : M) : Prop :=
  ∃ f, isAttempt E (GV E) α f ∧ GV E f v

lemma def_isV : Definable E 2 (fun v => isV E (v 0) (v 1)) :=
  (((def_isAttempt def_GV).rel2 0 2).and (def_GV.rel2 2 1)).ex.iff (fun v => by simp [isV, Fin.snoc])

lemma isV_exists_uniq (hZF : modelsZF E) {α : M} (hα : ordinal E α) : ∃! v, isV E α v := by
  obtain ⟨f, hf, hfu⟩ := transfinite_rec hZF (GV E) def_GV (GV_fun hZF) hα
  obtain ⟨v, hv, hvu⟩ := GV_fun hZF α f hα hf.1
  refine ⟨v, ⟨f, hf, hv⟩, ?_⟩
  rintro v' ⟨f', hf', hv'⟩
  have := hfu f' hf'; subst this
  exact hvu v' hv'

lemma mem_isV (hZF : modelsZF E) {α v x : M} (hα : ordinal E α) (hv : isV E α v) :
    E x v ↔ ∃ δ w, E δ α ∧ isV E δ w ∧ sub E x w := by
  rcases hv with ⟨f, hf, hGv⟩
  rw [hGv x]
  constructor
  · rintro ⟨δ, w, hδw, hxw⟩
    have hδα := graph_val_dom hZF hf.1 hδw
    obtain ⟨g, hrg, hGg⟩ := hf.2 δ w hδw
    have hδord := ordinal_mem hZF hα hδα
    have hgg : graph E g δ := restrict_graph hZF hf.1 (hα.1 δ hδα) hrg
    have hg_att : isAttempt E (GV E) δ g := by
      refine ⟨hgg, fun η u hηu => ?_⟩
      obtain ⟨hηδ, hfηu⟩ := (restrict_val hZF hrg).mp hηu
      obtain ⟨g', hrg', hGg'⟩ := hf.2 η u hfηu
      have hrg'_g : isRestrict E g η g' := by
        intro t; rw [hrg', hrg]
        exact ⟨fun ⟨ht, a, b, ha, hp⟩ => ⟨⟨ht, a, b, hδord.1 η hηδ a ha, hp⟩, a, b, ha, hp⟩,
               fun ⟨⟨ht, _⟩, a, b, ha, hp⟩ => ⟨ht, a, b, ha, hp⟩⟩
      exact ⟨g', hrg'_g, hGg'⟩
    exact ⟨δ, w, hδα, ⟨g, hg_att, hGg⟩, hxw⟩
  · rintro ⟨δ, w, hδα, ⟨g, hg_att, hGg⟩, hxw⟩
    obtain ⟨w', hδw', _⟩ := hf.1.1 δ hδα
    obtain ⟨g', hrg', hGg'⟩ := hf.2 δ w' hδw'
    have hδord := ordinal_mem hZF hα hδα
    have hgg' : graph E g' δ := restrict_graph hZF hf.1 (hα.1 δ hδα) hrg'
    have hg'_att : isAttempt E (GV E) δ g' := by
      refine ⟨hgg', fun η u hηu => ?_⟩
      obtain ⟨hηδ, hfηu⟩ := (restrict_val hZF hrg').mp hηu
      obtain ⟨g'', hrg'', hGg''⟩ := hf.2 η u hfηu
      have hrg''_g' : isRestrict E g' η g'' := by
        intro t; rw [hrg'', hrg']
        exact ⟨fun ⟨ht, a, b, ha, hp⟩ => ⟨⟨ht, a, b, hδord.1 η hηδ a ha, hp⟩, a, b, ha, hp⟩,
               fun ⟨⟨ht, _⟩, a, b, ha, hp⟩ => ⟨ht, a, b, ha, hp⟩⟩
      exact ⟨g'', hrg''_g', hGg''⟩
    have hgeq : g' = g := attempt_uniq hZF (GV_fun hZF) hδord hg'_att hg_att
    subst hgeq
    have hweq : w' = w := zf_ext hZF (fun u => (hGg' u).trans (hGg u).symm)
    subst hweq
    exact ⟨δ, w', hδw', hxw⟩

lemma isV_mono (hZF : modelsZF E) {δ α w v : M} (hα : ordinal E α) (hδα : E δ α)
    (hw : isV E δ w) (hv : isV E α v) : sub E w v := by
  intro x hxw
  obtain ⟨η, u, hηδ, hu, hxu⟩ := (mem_isV hZF (ordinal_mem hZF hα hδα) hw).mp hxw
  exact (mem_isV hZF hα hv).mpr ⟨η, u, hα.1 δ hδα η hηδ, hu, hxu⟩

-- Every set belongs to some V_α
lemma exists_V_mem (hZF : modelsZF E) (x : M) : ∃ α v, ordinal E α ∧ isV E α v ∧ E x v := by
  -- Build transitive closure T of {x} via transfinite recursion on ω
  let GTC : M → M → Prop := fun f y =>
    ∀ u, E u y ↔ u = x ∨ ∃ n, ∃ z, val E f n z ∧ ∃ t, E t z ∧ E u t
  have hGTC_def : Definable E 2 (fun v => GTC (v 0) (v 1)) := by
    have inner : Definable E 6 (fun w => val E (w 0) (w 3) (w 4) ∧ E (w 5) (w 4) ∧ E (w 2) (w 5)) :=
      (def_val.rel3 0 3 4).and ((Definable.mem 5 4).and (Definable.mem 2 5))
    have h2 : Definable E 3 (fun w => ∃ n, ∃ z, val E (w 0) n z ∧ ∃ t, E t z ∧ E (w 2) t) := by
      refine (inner.ex.ex.ex.iff (fun w => ?_))
      simp only [Fin.snoc]
      exact ⟨fun ⟨n, z, t, h1, h2, h3⟩ => ⟨n, z, h1, t, h2, h3⟩,
             fun ⟨n, z, h1, t, h2, h3⟩ => ⟨n, z, t, h1, h2, h3⟩⟩
    exact ((Definable.mem 2 1).biimp ((Definable.const_eq 2 x).or h2)).all.iff
      (fun v => by simp [GTC, Fin.snoc])
  have hGTC_fun : ∀ γ f, ordinal E γ → graph E f γ → ∃! y, GTC f y := by
    intro γ f _ hgf
    let UR : M → M → Prop := fun n u => ∃ z, val E f n z ∧ ∀ w, E w u ↔ ∃ t, E t z ∧ E w t
    have hUR : Definable E 2 (fun v => UR (v 0) (v 1)) := by
      have inner : Definable E 4 (fun w => E (w 3) (w 1) ↔ ∃ t, E t (w 2) ∧ E (w 3) t) :=
        (Definable.mem 3 1).biimp (((Definable.mem 4 2).and (Definable.mem 3 4)).ex.iff (fun w => by simp [Fin.snoc]; rfl))
      have hv : Definable E 3 (fun w => val E f (w 0) (w 2)) :=
        ((def_val.rel3 3 0 2).fixLast f).iff (fun w => by simp [Fin.snoc]; rfl)
      exact (hv.and (inner.all.iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff (fun v => by simp [UR, Fin.snoc])
    obtain ⟨S, hS⟩ := zf_repl hZF UR hUR γ (fun n hn => by
      obtain ⟨z, hz, _⟩ := hgf.1 n hn
      refine ⟨un hZF z, ⟨z, hz, fun _ => mem_un hZF⟩, ?_⟩
      rintro u' ⟨z', hz', hu'⟩
      have := graph_val_uniq hZF hgf hz' hz; subst this
      exact zf_ext hZF (fun w => (hu' w).trans (mem_un hZF).symm))
    let y := bun hZF (sng hZF x) (un hZF S)
    have hy : GTC f y := by
      intro u
      rw [mem_bun hZF, mem_sng hZF, mem_un hZF]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨w, hwS, huw⟩
        obtain ⟨n, _, z, hz, hw⟩ := (hS w).mp hwS
        exact ⟨n, z, hz, (hw u).mp huw⟩
      · rintro ⟨n, z, hz, t, htz, hut⟩
        exact ⟨un hZF z, (hS _).mpr ⟨n, graph_val_dom hZF hgf hz, z, hz, fun _ => mem_un hZF⟩,
          (mem_un hZF).mpr ⟨t, htz, hut⟩⟩
    exact ⟨y, hy, fun y' hy' => zf_ext hZF (fun u => (hy' u).trans (hy u).symm)⟩
  obtain ⟨F, hFatt, _⟩ := transfinite_rec hZF GTC hGTC_def hGTC_fun (ordinal_omega hZF)
  obtain ⟨ranF, hranF⟩ := zf_repl hZF (fun n z => val E F n z)
    (((def_val.rel3 2 0 1).fixLast F).iff (fun v => by simp [Fin.snoc])) (omega hZF) (fun n hn => hFatt.1.1 n hn)
  let T := un hZF ranF
  have hxT : E x T := by
    obtain ⟨z0, hz0, _⟩ := hFatt.1.1 (emp hZF) (emp_mem_omega hZF)
    obtain ⟨g0, _, hGg0⟩ := hFatt.2 (emp hZF) z0 hz0
    exact (mem_un hZF).mpr ⟨z0, (hranF z0).mpr ⟨emp hZF, emp_mem_omega hZF, hz0⟩, (hGg0 x).mpr (Or.inl rfl)⟩
  have hT_trans : ∀ z, E z T → sub E z T := by
    intro z hzT u huz
    obtain ⟨w, hwran, hzw⟩ := (mem_un hZF).mp hzT
    obtain ⟨n, hnω, hFnw⟩ := (hranF w).mp hwran
    have hsnω := suc_mem_omega hZF hnω
    obtain ⟨w', hFsn, _⟩ := hFatt.1.1 (suc hZF n) hsnω
    obtain ⟨g, hrg, hGg⟩ := hFatt.2 (suc hZF n) w' hFsn
    have hgnw : val E g n w := (restrict_val hZF hrg).mpr ⟨(mem_suc hZF).mpr (Or.inr rfl), hFnw⟩
    exact (mem_un hZF).mpr ⟨w', (hranF w').mpr ⟨suc hZF n, hsnω, hFsn⟩,
      (hGg u).mpr (Or.inr ⟨n, w, hgnw, z, hzw, huz⟩)⟩
  -- Suppose x is not in any V_α; take E-minimal counterexample y₀ in T
  by_contra hno
  let HasV : M → Prop := fun y => ∃ α, ∃ v, ordinal E α ∧ isV E α v ∧ E y v
  have hHasV : Definable E 1 (fun v => HasV (v 0)) :=
    ((def_ordinal.rel1 1).and ((def_isV.rel2 1 2).and (Definable.mem 0 2))).ex.ex.iff
      (fun v => by simp [HasV, Fin.snoc])
  obtain ⟨S, hS⟩ := zf_sep hZF (fun y => ¬ HasV y) hHasV.not T
  have hSne : ∃ y, E y S := ⟨x, (hS x).mpr ⟨hxT, fun ⟨α, v, hα, hv, hxv⟩ => hno ⟨α, v, hα, hv, hxv⟩⟩⟩
  obtain ⟨y₀, hy0S, hy0min⟩ := zf_reg hZF hSne
  obtain ⟨hy0T, hy0no⟩ := (hS y₀).mp hy0S
  have hy0_el : ∀ z, E z y₀ → HasV z := by
    intro z hzy0
    by_contra hno'
    exact hy0min z ((hS z).mpr ⟨hT_trans y₀ hy0T z hzy0, hno'⟩) hzy0
  -- Map each z ∈ y₀ to the least ordinal α with z ∈ V_α
  let Rk : M → M → Prop := fun z α =>
    ordinal E α ∧ (∃ v, isV E α v ∧ E z v) ∧ ∀ β, E β α → ¬ ∃ v, isV E β v ∧ E z v
  have hRk_def : Definable E 2 (fun v => Rk (v 0) (v 1)) := by
    let InV : M → M → Prop := fun z β => ∃ w, isV E β w ∧ E z w
    have hInV : Definable E 2 (fun v => InV (v 0) (v 1)) :=
      ((def_isV.rel2 1 2).and (Definable.mem 0 2)).ex.iff (fun v => by simp [InV, Fin.snoc])
    have hmin : Definable E 2 (fun v => ∀ β, E β (v 1) → ¬ InV (v 0) β) :=
      ((Definable.mem 2 1).imp ((hInV.rel2 0 2).not)).all.iff (fun v => by simp [Fin.snoc])
    exact ((def_ordinal.rel1 1).and (hInV.and hmin)).iff (fun v => by simp [Rk, InV])
  have hRk_fun : ∀ z, E z y₀ → ∃! α, Rk z α := by
    intro z hzy0
    obtain ⟨α₀, v₀, hα0, hv0, hzv0⟩ := hy0_el z hzy0
    let Qz : M → Prop := fun α => ∃ v, isV E α v ∧ E z v
    have hQz : Definable E 1 (fun v => Qz (v 0)) :=
      ((def_isV.rel2 0 1).and (Definable.const_mem_l z 1)).ex.iff (fun v => by simp [Qz, Fin.snoc])
    obtain ⟨α, ⟨hαord, hQzα, hαmin⟩, _⟩ := ordinal_least_pred hZF Qz hQz ⟨α₀, hα0, v₀, hv0, hzv0⟩
    refine ⟨α, ⟨hαord, hQzα, fun β hβα hQzβ => ?_⟩, ?_⟩
    · rcases hαmin β (ordinal_mem hZF hαord hβα) hQzβ with rfl | hlt
      · exact E_irrefl hZF α hβα
      · exact E_asymm hZF hβα hlt
    · rintro α' ⟨hα'ord, hQz', hmin'⟩
      rcases ordinal_trichotomy hZF hαord hα'ord with h | h | h
      · exact (hmin' α h hQzα).elim
      · exact h.symm
      · rcases hαmin α' hα'ord hQz' with rfl | hlt
        · exact (E_irrefl hZF α h).elim
        · exact (E_asymm hZF h hlt).elim
  obtain ⟨Rks, hRks⟩ := zf_repl hZF Rk hRk_def y₀ hRk_fun
  let α_sup := suc hZF (un hZF Rks)
  have hαsup_ord : ordinal E α_sup :=
    ordinal_suc hZF (ordinal_un hZF (fun α hα => by obtain ⟨_, _, hRk⟩ := (hRks α).mp hα; exact hRk.1))
  obtain ⟨v_sup, hv_sup, _⟩ := isV_exists_uniq hZF hαsup_ord
  obtain ⟨v_next, hv_next, _⟩ := isV_exists_uniq hZF (ordinal_suc hZF hαsup_ord)
  have hy0_sub : sub E y₀ v_sup := by
    intro z hzy0
    obtain ⟨α, hRk, _⟩ := hRk_fun z hzy0
    rcases hRk with ⟨hαord, ⟨v, hv, hzv⟩, hRkmin⟩
    have hRk : Rk z α := ⟨hαord, ⟨v, hv, hzv⟩, hRkmin⟩
    have hα_in : E α α_sup := by
      rw [mem_suc hZF]
      have hsub : sub E α (un hZF Rks) := fun u hu => (mem_un hZF).mpr ⟨α, (hRks α).mpr ⟨z, hzy0, hRk⟩, hu⟩
      have hun_ord : ordinal E (un hZF Rks) := ordinal_un hZF (fun β hβ => by obtain ⟨_, _, h⟩ := (hRks β).mp hβ; exact h.1)
      exact (ordinal_sub_iff hZF hαord hun_ord).mp hsub
    exact isV_mono hZF hαsup_ord hα_in hv hv_sup z hzv
  exact hy0no ⟨suc hZF α_sup, v_next, ordinal_suc hZF hαsup_ord, hv_next,
    (mem_isV hZF (ordinal_suc hZF hαsup_ord) hv_next).mpr ⟨α_sup, v_sup, (mem_suc hZF).mpr (Or.inr rfl), hv_sup, hy0_sub⟩⟩


-- Helper: if (a, r) is a strict well-ordering, then a is well-orderable
lemma wellOrderable_of_isWO (hZF : modelsZF E) {a r : M} (hwo : isWO E a r) :
    wellOrderable E a := by
  obtain ⟨α, ⟨f, hf⟩, _⟩ := wo_iso_ordinal hZF hwo
  refine ⟨α, hf.1, f, hf.2.1, hf.2.2.1, fun x₁ x₂ y h1 h2 => ?_⟩
  rcases hwo.2.2.2.1 x₁ x₂ (graph_val_dom hZF hf.2.1 h1) (graph_val_dom hZF hf.2.1 h2) with h | h | h
  · exact (E_irrefl hZF y ((hf.2.2.2.2 x₁ x₂ y y h1 h2).mp h)).elim
  · exact h
  · exact (E_irrefl hZF y ((hf.2.2.2.2 x₂ x₁ y y h2 h1).mp h)).elim

-- Rubin & Rubin (1963): if pow κ is well-orderable for every ordinal κ, then every V_α is well-orderable
lemma pow_wo_imp_V_wo (hZF : modelsZF E)
    (hPowWO : ∀ κ, ordinal E κ → wellOrderable E (pow hZF κ))
    {α v : M} (hα : ordinal E α) (hv : isV E α v) : wellOrderable E v := by
  by_contra hnotwo
  let BadV : M → Prop := fun β => ∃ w, isV E β w ∧ ¬ wellOrderable E w
  have hBadV : Definable E 1 (fun v => BadV (v 0)) := by
    have hWO_def : Definable E 1 (fun v => wellOrderable E (v 0)) :=
      ((def_ordinal.rel1 1).and (def_injects.rel2 0 1)).ex.iff (fun v => by simp [wellOrderable, Fin.snoc])
    exact ((def_isV.rel2 0 1).and (hWO_def.rel1 1).not).ex.iff (fun v => by simp [BadV, Fin.snoc])
  obtain ⟨lam, ⟨hlamord, ⟨v_lam, hv_lam, hv_lam_no⟩, hlam_min⟩, _⟩ :=
    ordinal_least_pred hZF BadV hBadV ⟨α, hα, v, hv, hnotwo⟩
  -- For every β ∈ lam, V_β is well-orderable; collect μ = ⋃ { hartogs V_β | β ∈ lam }
  let HR : M → M → Prop := fun β h => ∃ w, isV E β w ∧ ∀ x, E x h ↔ ordinal E x ∧ injects E x w
  have hHR : Definable E 2 (fun v => HR (v 0) (v 1)) := by
    have inner : Definable E 4 (fun u => E (u 3) (u 1) ↔ ordinal E (u 3) ∧ injects E (u 3) (u 2)) :=
      (Definable.mem 3 1).biimp ((def_ordinal.rel1 3).and (def_injects.rel2 3 2))
    exact ((def_isV.rel2 0 2).and (inner.all.iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff
      (fun v => by simp [HR, Fin.snoc])
  obtain ⟨Hset, hHset⟩ := zf_repl hZF HR hHR lam (fun β hβ => by
    obtain ⟨w, hw, hwu⟩ := isV_exists_uniq hZF (ordinal_mem hZF hlamord hβ)
    refine ⟨hartogs hZF w, ⟨w, hw, fun _ => mem_hartogs hZF⟩, ?_⟩
    rintro h' ⟨w', hw', hh'⟩
    have := hwu w' hw'; subst this
    exact zf_ext hZF (fun x => (hh' x).trans (mem_hartogs hZF).symm))
  let μ := un hZF Hset
  have hμord : ordinal E μ := ordinal_un hZF (fun h hh => by
    obtain ⟨β, _, w, _, hspec⟩ := (hHset h).mp hh
    have : h = hartogs hZF w := zf_ext hZF (fun x => (hspec x).trans (mem_hartogs hZF).symm)
    rw [this]; exact ordinal_hartogs hZF w)
  -- Key bound: for every β ∈ lam and every strict well-ordering r of V_β, its order-type τ ∈ μ!
  have hμ_bound : ∀ β w r τ g, E β lam → isV E β w → isWO E w r → isOrdIso E w r τ g → E τ μ := by
    intro β w r τ g hβ hw hwo hg
    -- Invert g to get injects τ w
    have hg_inj : ∀ x₁ x₂ y, val E g x₁ y → val E g x₂ y → x₁ = x₂ := by
      intro x₁ x₂ y h1 h2
      rcases hwo.2.2.2.1 x₁ x₂ (graph_val_dom hZF hg.2.1 h1) (graph_val_dom hZF hg.2.1 h2) with hlt | heq | hlt
      · exact (E_irrefl hZF y ((hg.2.2.2.2 x₁ x₂ y y h1 h2).mp hlt)).elim
      · exact heq
      · exact (E_irrefl hZF y ((hg.2.2.2.2 x₂ x₁ y y h2 h1).mp hlt)).elim
    let Ginv : M → M → Prop := fun y x => val E g x y
    have hGinv : Definable E 2 (fun v => Ginv (v 0) (v 1)) :=
      ((def_val.rel3 2 1 0).fixLast g).iff (fun v => by simp [Ginv, Fin.snoc])
    obtain ⟨gi, hggi, hvgi⟩ := zf_repl_graph hZF Ginv hGinv τ (fun y hy => by
      obtain ⟨x, _, hxy⟩ := hg.2.2.2.1 y hy
      exact ⟨x, hxy, fun x' hx' => hg_inj x' x y hx' hxy⟩)
    have hτ_inj : injects E τ w :=
      ⟨gi, hggi, fun y x hyx => graph_val_dom hZF hg.2.1 ((hvgi y x).mp hyx).2,
       fun y₁ y₂ x h1 h2 => graph_val_uniq hZF hg.2.1 ((hvgi y₁ x).mp h1).2 ((hvgi y₂ x).mp h2).2⟩
    exact (mem_un hZF).mpr ⟨hartogs hZF w, (hHset _).mpr ⟨β, hβ, w, hw, fun _ => mem_hartogs hZF⟩,
      (mem_hartogs hZF).mpr ⟨hg.1, hτ_inj⟩⟩
  -- Fix ONE injection ι : pow μ ↪ δ into an ordinal δ
  obtain ⟨δ, hδord, ι, hgι, hrι, hiι⟩ := hPowWO μ hμord
  -- Helper predicates for the transfinite recursion on suc lam
  let GoodF : M → M → Prop := fun β f =>
    ordinal E β ∧ graph E f β ∧
    ∀ γ, E γ β → ∃ w, ∃ r, ∃ τ, ∃ g, isV E γ w ∧ val E f γ r ∧ isWO E w r ∧ isOrdIso E w r τ g ∧ E τ μ
  have hGoodF_def : Definable E 2 (fun v => GoodF (v 0) (v 1)) := by
    have inner : Definable E 7 (fun u => isV E (u 2) (u 3) ∧ val E (u 1) (u 2) (u 4) ∧
        isWO E (u 3) (u 4) ∧ isOrdIso E (u 3) (u 4) (u 5) (u 6) ∧ E (u 5) μ) :=
      (def_isV.rel2 2 3).and ((def_val.rel3 1 2 4).and ((def_isWO.rel2 3 4).and
        ((def_isOrdIso.rel4 3 4 5 6).and (Definable.const_mem_r 5 μ))))
    have hall : Definable E 2 (fun v => ∀ γ, E γ (v 0) → ∃ w, ∃ r, ∃ τ, ∃ g,
        isV E γ w ∧ val E (v 1) γ r ∧ isWO E w r ∧ isOrdIso E w r τ g ∧ E τ μ) :=
      ((Definable.mem 2 0).imp (inner.ex.ex.ex.ex.iff (fun w => by simp [Fin.snoc]; rfl))).all.iff
        (fun v => by simp [Fin.snoc])
    exact ((def_ordinal.rel1 0).and ((def_graph.rel2 1 0).and hall)).iff (fun v => by simp [GoodF])
  -- Rank of x ∈ V_β: least γ ∈ β with sub E x V_γ
  let RkV : M → M → M → Prop := fun β x γ =>
    E γ β ∧ (∃ w, isV E γ w ∧ sub E x w) ∧ ∀ γ', E γ' γ → ¬ ∃ w, isV E γ' w ∧ sub E x w
  have hRkV_def : Definable E 3 (fun v => RkV (v 0) (v 1) (v 2)) := by
    let SubV : M → M → Prop := fun x γ => ∃ w, isV E γ w ∧ sub E x w
    have hSubV : Definable E 2 (fun v => SubV (v 0) (v 1)) :=
      ((def_isV.rel2 1 2).and (def_sub.rel2 0 2)).ex.iff (fun v => by simp [SubV, Fin.snoc])
    have hmin : Definable E 3 (fun v => ∀ γ', E γ' (v 2) → ¬ SubV (v 1) γ') :=
      ((Definable.mem 3 2).imp (hSubV.rel2 1 3).not).all.iff (fun v => by simp [Fin.snoc]; rfl)
    exact ((Definable.mem 2 0).and ((hSubV.rel2 1 2).and hmin)).iff (fun v => by simp [RkV, SubV])
  -- Image of x under g: Img g x s := ∀ u, E u s ↔ ∃ z, E z x ∧ val E g z u
  let Img : M → M → M → Prop := fun g x s => ∀ u, E u s ↔ ∃ z, E z x ∧ val E g z u
  have hImg_def : Definable E 3 (fun v => Img (v 0) (v 1) (v 2)) :=
    ((Definable.mem 3 2).biimp (((Definable.mem 4 1).and (def_val.rel3 0 4 3)).ex.iff
      (fun w => by simp [Fin.snoc]; rfl))).all.iff (fun v => by simp [Img, Fin.snoc]; rfl)
  -- Code of x at stage γ using f: Code f γ x u := ∃ w r τ g s, isV γ w ∧ val f γ r ∧ isOrdIso w r τ g ∧ Img g x s ∧ val ι s u
  let Code : M → M → M → M → Prop := fun f γ x u =>
    ∃ w, ∃ r, ∃ τ, ∃ g, ∃ s, isV E γ w ∧ val E f γ r ∧ isOrdIso E w r τ g ∧ Img g x s ∧ val E ι s u
  have hCode_def : Definable E 4 (fun v => Code (v 0) (v 1) (v 2) (v 3)) := by
    have inner : Definable E 9 (fun u => isV E (u 1) (u 4) ∧ val E (u 0) (u 1) (u 5) ∧
        isOrdIso E (u 4) (u 5) (u 6) (u 7) ∧ Img (u 7) (u 2) (u 8) ∧ val E ι (u 8) (u 3)) :=
      (def_isV.rel2 1 4).and ((def_val.rel3 0 1 5).and ((def_isOrdIso.rel4 4 5 6 7).and
        ((hImg_def.rel3 7 2 8).and (((def_val.rel3 9 8 3).fixLast ι).iff (fun u => by simp [Fin.snoc]; rfl)))))
    exact inner.ex.ex.ex.ex.ex.iff (fun v => by simp [Code, Fin.snoc]; rfl)
  -- Pairwise comparison at stage β given f
  let LtStep : M → M → M → M → Prop := fun β f x y =>
    ∃ γ₁, ∃ γ₂, RkV β x γ₁ ∧ RkV β y γ₂ ∧
      (E γ₁ γ₂ ∨ (γ₁ = γ₂ ∧ ∃ u₁, ∃ u₂, Code f γ₁ x u₁ ∧ Code f γ₁ y u₂ ∧ E u₁ u₂))
  have hLtStep_def : Definable E 4 (fun v => LtStep (v 0) (v 1) (v 2) (v 3)) := by
    have hu : Definable E 6 (fun w => ∃ u₁, ∃ u₂, Code (w 1) (w 4) (w 2) u₁ ∧ Code (w 1) (w 4) (w 3) u₂ ∧ E u₁ u₂) :=
      ((hCode_def.rel4 1 4 2 6).and ((hCode_def.rel4 1 4 3 7).and (Definable.mem 6 7))).ex.ex.iff
        (fun w => by simp [Fin.snoc]; rfl)
    have inner : Definable E 6 (fun w => RkV (w 0) (w 2) (w 4) ∧ RkV (w 0) (w 3) (w 5) ∧
        (E (w 4) (w 5) ∨ (w 4 = w 5 ∧ ∃ u₁, ∃ u₂, Code (w 1) (w 4) (w 2) u₁ ∧ Code (w 1) (w 4) (w 3) u₂ ∧ E u₁ u₂))) :=
      (hRkV_def.rel3 0 2 4).and ((hRkV_def.rel3 0 3 5).and
        ((Definable.mem 4 5).or ((Definable.eq 4 5).and hu)))
    exact inner.ex.ex.iff (fun v => by simp [LtStep, Fin.snoc]; rfl)
  -- Step relation GW f y for transfinite recursion
  let GW : M → M → Prop := fun f y =>
    (∃ β, ∃ vβ, GoodF β f ∧ isV E β vβ ∧
      ∀ t, E t y ↔ ∃ x₁, ∃ x₂, E x₁ vβ ∧ E x₂ vβ ∧ pair E x₁ x₂ t ∧ LtStep β f x₁ x₂) ∨
    ((¬ ∃ β, GoodF β f) ∧ empty E y)
  have hGW_def : Definable E 2 (fun v => GW (v 0) (v 1)) := by
    have h1a : Definable E 7 (fun u => E (u 5) (u 3) ∧ E (u 6) (u 3) ∧ pair E (u 5) (u 6) (u 4) ∧ LtStep (u 2) (u 0) (u 5) (u 6)) :=
      (Definable.mem 5 3).and ((Definable.mem 6 3).and ((def_pair.rel3 5 6 4).and (hLtStep_def.rel4 2 0 5 6)))
    have h1b : Definable E 4 (fun w => ∀ t, E t (w 1) ↔ ∃ x₁, ∃ x₂, E x₁ (w 3) ∧ E x₂ (w 3) ∧ pair E x₁ x₂ t ∧ LtStep (w 2) (w 0) x₁ x₂) :=
      ((Definable.mem 4 1).biimp (h1a.ex.ex.iff (fun u => by simp [Fin.snoc]; rfl))).all.iff
        (fun w => by simp [Fin.snoc]; rfl)
    have h1 : Definable E 2 (fun v => ∃ β, ∃ vβ, GoodF β (v 0) ∧ isV E β vβ ∧
        ∀ t, E t (v 1) ↔ ∃ x₁, ∃ x₂, E x₁ vβ ∧ E x₂ vβ ∧ pair E x₁ x₂ t ∧ LtStep β (v 0) x₁ x₂) :=
      ((hGoodF_def.rel2 2 0).and ((def_isV.rel2 2 3).and h1b)).ex.ex.iff (fun v => by simp [Fin.snoc])
    have h2 : Definable E 2 (fun v => (¬ ∃ β, GoodF β (v 0)) ∧ empty E (v 1)) :=
      (((hGoodF_def.rel2 2 0).ex.iff (fun v => by simp [Fin.snoc])).not).and (def_empty.rel1 1)
    exact (h1.or h2).iff (fun v => by simp [GW])
  have hGW_fun : ∀ β f, ordinal E β → graph E f β → ∃! y, GW f y := by
    intro β f hβ hgf
    -- First note β is uniquely determined by graph E f β
    have hβ_uniq : ∀ β', GoodF β' f → β' = β := by
      intro β' ⟨_, hgf', _⟩
      refine zf_ext hZF (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · obtain ⟨y, hy, _⟩ := hgf'.1 x hx; exact graph_val_dom hZF hgf hy
      · obtain ⟨y, hy, _⟩ := hgf.1 x hx; exact graph_val_dom hZF hgf' hy
    by_cases hgood : GoodF β f
    · obtain ⟨vβ, hvβ, hvβu⟩ := isV_exists_uniq hZF hβ
      let P : M → Prop := fun t => ∃ x₁, ∃ x₂, E x₁ vβ ∧ E x₂ vβ ∧ pair E x₁ x₂ t ∧ LtStep β f x₁ x₂
      have hP : Definable E 1 (fun v => P (v 0)) := by
        have hlt : Definable E 3 (fun w => LtStep β f (w 1) (w 2)) :=
          (((hLtStep_def.rel4 3 4 1 2).fixLast f).fixLast β).iff (fun w => by simp [Fin.snoc]; rfl)
        exact ((Definable.const_mem_r 1 vβ).and ((Definable.const_mem_r 2 vβ).and
          ((def_pair.rel3 1 2 0).and hlt))).ex.ex.iff (fun v => by simp [P, Fin.snoc])
      obtain ⟨y, hy⟩ := zf_sep hZF P hP (cart hZF vβ vβ)
      have hyspec : ∀ t, E t y ↔ ∃ x₁, ∃ x₂, E x₁ vβ ∧ E x₂ vβ ∧ pair E x₁ x₂ t ∧ LtStep β f x₁ x₂ := by
        intro t; rw [hy t]
        exact ⟨fun h => h.2, fun ⟨x₁, x₂, hx1, hx2, hp, hlt⟩ =>
          ⟨pair_eq hZF hp ▸ pr_mem_cart hZF hx1 hx2, x₁, x₂, hx1, hx2, hp, hlt⟩⟩
      refine ⟨y, Or.inl ⟨β, vβ, hgood, hvβ, hyspec⟩, ?_⟩
      rintro y' (⟨β', vβ', hgood', hvβ', hy'⟩ | ⟨hno, _⟩)
      · have hβeq := hβ_uniq β' hgood'; subst hβeq
        have hveq := hvβu vβ' hvβ'; subst hveq
        exact zf_ext hZF (fun t => (hy' t).trans (hyspec t).symm)
      · exact (hno ⟨β, hgood⟩).elim
    · refine ⟨emp hZF, Or.inr ⟨fun ⟨β', hgood'⟩ => hgood (hβ_uniq β' hgood' ▸ hgood'), emp_spec hZF⟩, ?_⟩
      rintro y' (⟨β', _, hgood', _, _⟩ | ⟨_, hemp⟩)
      · exact (hgood (hβ_uniq β' hgood' ▸ hgood')).elim
      · exact zf_ext hZF (fun t => ⟨fun ht => (hemp t ht).elim, fun ht => (emp_spec hZF t ht).elim⟩)
  -- Run transfinite recursion on suc lam!
  obtain ⟨W, hWatt, _⟩ := transfinite_rec hZF GW hGW_def hGW_fun (ordinal_suc hZF hlamord)
  -- Helper: if GoodF β f and isV β vβ and y satisfies the good branch of GW f y, then isWO E vβ y!
  have hstep_wo : ∀ β f vβ y, GoodF β f → isV E β vβ →
      (∀ t, E t y ↔ ∃ x₁, ∃ x₂, E x₁ vβ ∧ E x₂ vβ ∧ pair E x₁ x₂ t ∧ LtStep β f x₁ x₂) →
      isWO E vβ y := by
    intro β f vβ y hgood hvβ hy
    rcases hgood with ⟨hβord, hgf, hgood_el⟩
    -- Every x ∈ vβ has a unique RkV β x γ
    have hRk_uniq : ∀ x, E x vβ → ∃! γ, RkV β x γ := by
      intro x hx
      obtain ⟨γ₀, w₀, hγ0, hw0, hxw0⟩ := (mem_isV hZF hβord hvβ).mp hx
      let Qx : M → Prop := fun γ => ∃ w, isV E γ w ∧ sub E x w
      have hQx : Definable E 1 (fun v => Qx (v 0)) :=
        ((def_isV.rel2 0 1).and (((def_sub.rel2 2 1).fixLast x).iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff
          (fun v => by simp [Qx, Fin.snoc])
      obtain ⟨γ, ⟨hγord, hQxγ, hγmin⟩, _⟩ := ordinal_least_pred hZF Qx hQx ⟨γ₀, ordinal_mem hZF hβord hγ0, w₀, hw0, hxw0⟩
      have hγβ : E γ β := by
        rcases hγmin γ₀ (ordinal_mem hZF hβord hγ0) ⟨w₀, hw0, hxw0⟩ with rfl | hlt
        · exact hγ0
        · exact hβord.1 γ₀ hγ0 γ hlt
      refine ⟨γ, ⟨hγβ, hQxγ, fun γ' hγ'γ hQx' => ?_⟩, ?_⟩
      · rcases hγmin γ' (ordinal_mem hZF hγord hγ'γ) hQx' with rfl | hlt
        · exact E_irrefl hZF γ hγ'γ
        · exact E_asymm hZF hγ'γ hlt
      · rintro γ' ⟨hγ'β, hQx', hmin'⟩
        rcases hβord.2.2 γ γ' hγβ hγ'β with h | h | h
        · exact (hmin' γ h hQxγ).elim
        · exact h.symm
        · rcases hγmin γ' (ordinal_mem hZF hβord hγ'β) hQx' with rfl | hlt
          · exact (E_irrefl hZF γ h).elim
          · exact (E_asymm hZF h hlt).elim
    -- Every x ∈ vβ with RkV β x γ has a unique Code f γ x u with E u δ, and Code is injective in x!
    have hCode_uniq : ∀ γ x, E γ β → (∃ w, isV E γ w ∧ sub E x w) → ∃! u, Code f γ x u ∧ E u δ := by
      intro γ x hγβ ⟨w, hw, hxw⟩
      obtain ⟨w', r, τ, g, hw', hfr, hwo, hg, hτμ⟩ := hgood_el γ hγβ
      have hweq : w' = w := (isV_exists_uniq hZF (ordinal_mem hZF hβord hγβ)).choose_spec.2 w' hw' |>.trans
        ((isV_exists_uniq hZF (ordinal_mem hZF hβord hγβ)).choose_spec.2 w hw).symm
      subst hweq
      -- Build s = g[x] ⊆ τ ⊆ μ
      obtain ⟨s, hs⟩ := zf_repl hZF (fun z u => val E g z u)
        (((def_val.rel3 2 0 1).fixLast g).iff (fun v => by simp [Fin.snoc])) x (fun z hz => hg.2.1.1 z (hxw z hz))
      have hs_pow : E s (pow hZF μ) := by
        rw [mem_pow hZF]
        intro u hu
        obtain ⟨z, _, hgzu⟩ := (hs u).mp hu
        exact hμord.1 τ hτμ u (hg.2.2.1 z u hgzu)
      obtain ⟨u, hιsu, _⟩ := hgι.1 s hs_pow
      refine ⟨u, ⟨⟨w', r, τ, g, s, hw', hfr, hg, hs, hιsu⟩, hrι s u hιsu⟩, ?_⟩
      rintro u' ⟨⟨w₂, r₂, τ₂, g₂, s₂, hw₂, hfr₂, hg₂, hs₂, hι₂⟩, _⟩
      have ew : w₂ = w' := (isV_exists_uniq hZF (ordinal_mem hZF hβord hγβ)).choose_spec.2 w₂ hw₂ |>.trans
        ((isV_exists_uniq hZF (ordinal_mem hZF hβord hγβ)).choose_spec.2 w' hw').symm
      subst ew
      have er : r₂ = r := graph_val_uniq hZF hgf hfr₂ hfr
      subst er
      have ⟨eτ, eg⟩ := ordIso_uniq hZF hwo hg₂ hg
      subst eτ; subst eg
      have es : s₂ = s := zf_ext hZF (fun z => (hs₂ z).trans (hs z).symm)
      subst es
      exact graph_val_uniq hZF hgι hι₂ hιsu
    have hCode_inj : ∀ γ x₁ x₂ u, E γ β → (∃ w, isV E γ w ∧ sub E x₁ w) → (∃ w, isV E γ w ∧ sub E x₂ w) →
        Code f γ x₁ u → Code f γ x₂ u → x₁ = x₂ := by
      intro γ x₁ x₂ u hγβ ⟨w₁, hw₁, hxw₁⟩ ⟨w₂, hw₂, hxw₂⟩ hC1 hC2
      rcases hC1 with ⟨w, r, τ, g, s₁, hw, hfr, hg, hs1, hι1⟩
      rcases hC2 with ⟨w', r', τ', g', s₂, hw', hfr', hg', hs2, hι2⟩
      obtain ⟨w₀, r₀, τ₀, g₀, hw₀, hfr₀, hwo₀, _, _⟩ := hgood_el γ hγβ
      have huniqV := (isV_exists_uniq hZF (ordinal_mem hZF hβord hγβ)).choose_spec.2
      have e1 : w = w₀ := (huniqV w hw).trans (huniqV w₀ hw₀).symm
      have e2 : w' = w₀ := (huniqV w' hw').trans (huniqV w₀ hw₀).symm
      have e3 : w₁ = w₀ := (huniqV w₁ hw₁).trans (huniqV w₀ hw₀).symm
      have e4 : w₂ = w₀ := (huniqV w₂ hw₂).trans (huniqV w₀ hw₀).symm
      subst e1; subst e2; subst e3; subst e4
      have er1 : r = r₀ := graph_val_uniq hZF hgf hfr hfr₀
      have er2 : r' = r₀ := graph_val_uniq hZF hgf hfr' hfr₀
      subst er1; subst er2
      have ⟨eτ, eg⟩ := ordIso_uniq hZF hwo₀ hg hg'
      subst eτ; subst eg
      have es : s₁ = s₂ := hiι s₁ s₂ u hι1 hι2
      subst es
      have hg_inj : ∀ a b c, val E g a c → val E g b c → a = b := by
        intro a b c h1 h2
        rcases hwo₀.2.2.2.1 a b (graph_val_dom hZF hg.2.1 h1) (graph_val_dom hZF hg.2.1 h2) with hlt | heq | hlt
        · exact (E_irrefl hZF c ((hg.2.2.2.2 a b c c h1 h2).mp hlt)).elim
        · exact heq
        · exact (E_irrefl hZF c ((hg.2.2.2.2 b a c c h2 h1).mp hlt)).elim
      refine zf_ext hZF (fun z => ⟨?_, ?_⟩)
      · intro hz1
        obtain ⟨c, hgzc, _⟩ := hg.2.1.1 z (hxw₁ z hz1)
        obtain ⟨z', hz'2, hgz'c⟩ := (hs2 c).mp ((hs1 c).mpr ⟨z, hz1, hgzc⟩)
        rwa [hg_inj z z' c hgzc hgz'c]
      · intro hz2
        obtain ⟨c, hgzc, _⟩ := hg.2.1.1 z (hxw₂ z hz2)
        obtain ⟨z', hz'1, hgz'c⟩ := (hs1 c).mp ((hs2 c).mpr ⟨z, hz2, hgzc⟩)
        rwa [hg_inj z z' c hgzc hgz'c]
    have hy_val : ∀ x₁ x₂, E x₁ vβ → E x₂ vβ → (val E y x₁ x₂ ↔ LtStep β f x₁ x₂) := by
      intro x₁ x₂ hx1 hx2
      rw [val_iff hZF, hy]
      constructor
      · rintro ⟨x₁', x₂', _, _, hp, hlt⟩
        obtain ⟨rfl, rfl⟩ := pair_inj hZF (pair_eq hZF hp); exact hlt
      · intro hlt; exact ⟨x₁, x₂, hx1, hx2, pr_pair hZF x₁ x₂, hlt⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; obtain ⟨x₁, x₂, hx1, hx2, hp, _⟩ := (hy t).mp ht; exact ⟨x₁, x₂, hx1, hx2, hp⟩
    · intro x hx hxx
      obtain ⟨γ₁, γ₂, hR1, hR2, hlt⟩ := (hy_val x x hx hx).mp hxx
      have hγeq : γ₁ = γ₂ := (hRk_uniq x hx).choose_spec.2 γ₁ hR1 |>.trans ((hRk_uniq x hx).choose_spec.2 γ₂ hR2).symm
      subst hγeq
      rcases hlt with h | ⟨_, u₁, u₂, hC1, hC2, hu12⟩
      · exact E_irrefl hZF γ₁ h
      · have hu1δ : E u₁ δ := by rcases hC1 with ⟨_, _, _, _, s, _, _, _, _, hιs⟩; exact hrι s u₁ hιs
        have hu2δ : E u₂ δ := by rcases hC2 with ⟨_, _, _, _, s, _, _, _, _, hιs⟩; exact hrι s u₂ hιs
        have hueq : u₁ = u₂ := (hCode_uniq γ₁ x hR1.1 hR1.2.1).choose_spec.2 u₁ ⟨hC1, hu1δ⟩ |>.trans
          ((hCode_uniq γ₁ x hR1.1 hR1.2.1).choose_spec.2 u₂ ⟨hC2, hu2δ⟩).symm
        subst hueq; exact E_irrefl hZF u₁ hu12
    · intro x₁ x₂ x₃ hx1 hx2 hx3 h12 h23
      rw [hy_val x₁ x₃ hx1 hx3]
      obtain ⟨γ₁, γ₂, hR1, hR2, hlt1⟩ := (hy_val x₁ x₂ hx1 hx2).mp h12
      obtain ⟨γ₂', γ₃, hR2', hR3, hlt2⟩ := (hy_val x₂ x₃ hx2 hx3).mp h23
      have eγ2 : γ₂ = γ₂' := (hRk_uniq x₂ hx2).choose_spec.2 γ₂ hR2 |>.trans ((hRk_uniq x₂ hx2).choose_spec.2 γ₂' hR2').symm
      subst eγ2
      refine ⟨γ₁, γ₃, hR1, hR3, ?_⟩
      rcases hlt1 with h1 | ⟨rfl, u₁, u₂, hC1, hC2, hu12⟩ <;> rcases hlt2 with h2 | ⟨rfl, u₂', u₃, hC2', hC3, hu23⟩
      · exact Or.inl (hβord.2.1 γ₁ γ₂ γ₃ hR1.1 hR2.1 hR3.1 h1 h2)
      · exact Or.inl h1
      · exact Or.inl h2
      · have hu2δ : E u₂ δ := by rcases hC2 with ⟨_, _, _, _, s, _, _, _, _, hιs⟩; exact hrι s u₂ hιs
        have hu2'δ : E u₂' δ := by rcases hC2' with ⟨_, _, _, _, s, _, _, _, _, hιs⟩; exact hrι s u₂' hιs
        have eu2 : u₂ = u₂' := (hCode_uniq γ₁ x₂ hR2.1 hR2.2.1).choose_spec.2 u₂ ⟨hC2, hu2δ⟩ |>.trans
          ((hCode_uniq γ₁ x₂ hR2.1 hR2.2.1).choose_spec.2 u₂' ⟨hC2', hu2'δ⟩).symm
        subst eu2
        have hu1δ : E u₁ δ := by rcases hC1 with ⟨_, _, _, _, s, _, _, _, _, hιs⟩; exact hrι s u₁ hιs
        have hu3δ : E u₃ δ := by rcases hC3 with ⟨_, _, _, _, s, _, _, _, _, hιs⟩; exact hrι s u₃ hιs
        exact Or.inr ⟨rfl, u₁, u₃, hC1, hC3, hδord.2.1 u₁ u₂ u₃ hu1δ hu2δ hu3δ hu12 hu23⟩
    · intro x₁ x₂ hx1 hx2
      rw [hy_val x₁ x₂ hx1 hx2, hy_val x₂ x₁ hx2 hx1]
      obtain ⟨γ₁, hR1, _⟩ := hRk_uniq x₁ hx1
      obtain ⟨γ₂, hR2, _⟩ := hRk_uniq x₂ hx2
      rcases hβord.2.2 γ₁ γ₂ hR1.1 hR2.1 with h | rfl | h
      · exact Or.inl ⟨γ₁, γ₂, hR1, hR2, Or.inl h⟩
      · obtain ⟨u₁, ⟨hC1, hu1δ⟩, _⟩ := hCode_uniq γ₁ x₁ hR1.1 hR1.2.1
        obtain ⟨u₂, ⟨hC2, hu2δ⟩, _⟩ := hCode_uniq γ₁ x₂ hR2.1 hR2.2.1
        rcases hδord.2.2 u₁ u₂ hu1δ hu2δ with hu | rfl | hu
        · exact Or.inl ⟨γ₁, γ₁, hR1, hR2, Or.inr ⟨rfl, u₁, u₂, hC1, hC2, hu⟩⟩
        · exact Or.inr (Or.inl (hCode_inj γ₁ x₁ x₂ u₁ hR1.1 hR1.2.1 hR2.2.1 hC1 hC2))
        · exact Or.inr (Or.inr ⟨γ₁, γ₁, hR2, hR1, Or.inr ⟨rfl, u₂, u₁, hC2, hC1, hu⟩⟩)
      · exact Or.inr (Or.inr ⟨γ₂, γ₁, hR2, hR1, Or.inl h⟩)
    · intro s hsub hne
      -- Take least γ₀ in { rk(x) | x ∈ s }, then least u₀ in { code(γ₀, x) | x ∈ s, rk(x) = γ₀ }
      let P1 : M → Prop := fun γ => ∃ x, E x s ∧ RkV β x γ
      have hP1 : Definable E 1 (fun v => P1 (v 0)) :=
        ((Definable.const_mem_r 1 s).and
          (((hRkV_def.rel3 2 1 0).fixLast β).iff (fun w => by simp [Fin.snoc]; rfl))).ex.iff
          (fun v => by simp [P1, Fin.snoc])
      obtain ⟨x₀, hx0s⟩ := hne
      obtain ⟨γ_init, hR_init, _⟩ := hRk_uniq x₀ (hsub x₀ hx0s)
      obtain ⟨γ₀, ⟨hγ0ord, ⟨x₁, hx1s, hRx1⟩, hγ0min⟩, _⟩ :=
        ordinal_least_pred hZF P1 hP1 ⟨γ_init, ordinal_mem hZF hβord hR_init.1, x₀, hx0s, hR_init⟩
      let P2 : M → Prop := fun u => ∃ x, E x s ∧ RkV β x γ₀ ∧ Code f γ₀ x u
      have hP2 : Definable E 1 (fun v => P2 (v 0)) := by
        have hRk' : Definable E 2 (fun w => RkV β (w 1) γ₀) :=
          (((hRkV_def.rel3 2 1 3).fixLast γ₀).fixLast β).iff (fun w => by simp [Fin.snoc])
        have hCode' : Definable E 2 (fun w => Code f γ₀ (w 1) (w 0)) :=
          (((hCode_def.rel4 2 3 1 0).fixLast γ₀).fixLast f).iff (fun w => by simp [Fin.snoc])
        exact ((Definable.const_mem_r 1 s).and (hRk'.and hCode')).ex.iff (fun v => by simp [P2, Fin.snoc])
      obtain ⟨u_init, ⟨hC_init, hu_init_δ⟩, _⟩ := hCode_uniq γ₀ x₁ hRx1.1 hRx1.2.1
      obtain ⟨u₀, ⟨_, ⟨m, hms, hRm, hCm⟩, hu0min⟩, _⟩ :=
        ordinal_least_pred hZF P2 hP2 ⟨u_init, ordinal_mem hZF hδord hu_init_δ, x₁, hx1s, hRx1, hC_init⟩
      refine ⟨m, hms, fun x hxs hyxm => ?_⟩
      obtain ⟨γx, γm, hRx, hRm', hlt⟩ := (hy_val x m (hsub x hxs) (hsub m hms)).mp hyxm
      have eγm : γm = γ₀ := (hRk_uniq m (hsub m hms)).choose_spec.2 γm hRm' |>.trans
        ((hRk_uniq m (hsub m hms)).choose_spec.2 γ₀ hRm).symm
      subst eγm
      rcases hlt with hγlt | ⟨rfl, ux, um, hCx, hCm', hult⟩
      · rcases hγ0min γx (ordinal_mem hZF hβord hRx.1) ⟨x, hxs, hRx⟩ with he | hlt'
        · exact E_irrefl hZF γx (he ▸ hγlt)
        · exact E_asymm hZF hγlt hlt'
      · have humδ : E um δ := by rcases hCm' with ⟨_, _, _, _, s', _, _, _, _, hιs⟩; exact hrι s' um hιs
        have hu0δ : E u₀ δ := by rcases hCm with ⟨_, _, _, _, s', _, _, _, _, hιs⟩; exact hrι s' u₀ hιs
        have eum : um = u₀ := (hCode_uniq γx m hRm.1 hRm.2.1).choose_spec.2 um ⟨hCm', humδ⟩ |>.trans
          ((hCode_uniq γx m hRm.1 hRm.2.1).choose_spec.2 u₀ ⟨hCm, hu0δ⟩).symm
        subst eum
        have huxδ : E ux δ := by rcases hCx with ⟨_, _, _, _, s', _, _, _, _, hιs⟩; exact hrι s' ux hιs
        rcases hu0min ux (ordinal_mem hZF hδord huxδ) ⟨x, hxs, hRx, hCx⟩ with he | hlt'
        · exact E_irrefl hZF ux (he ▸ hult)
        · exact E_asymm hZF hult hlt'
  -- Prove by least counterexample that for every β ∈ suc lam, W(β) is a well-ordering of V_β!
  have hall_W : ∀ β, E β (suc hZF lam) → ∃ w r, isV E β w ∧ val E W β r ∧ isWO E w r := by
    by_contra hno
    push Not at hno
    let BadW : M → Prop := fun β => E β (suc hZF lam) ∧ ¬ ∃ w, ∃ r, isV E β w ∧ val E W β r ∧ isWO E w r
    have hBadW : Definable E 1 (fun v => BadW (v 0)) := by
      have hvw : Definable E 3 (fun u => val E W (u 0) (u 2)) :=
        ((def_val.rel3 3 0 2).fixLast W).iff (fun u => by simp [Fin.snoc]; rfl)
      have hex : Definable E 1 (fun v => ∃ w, ∃ r, isV E (v 0) w ∧ val E W (v 0) r ∧ isWO E w r) :=
        ((def_isV.rel2 0 1).and (hvw.and (def_isWO.rel2 1 2))).ex.ex.iff (fun v => by simp [Fin.snoc])
      exact ((Definable.const_mem_r 0 (suc hZF lam)).and hex.not).iff (fun v => by simp [BadW])
    obtain ⟨β₀, hβ0mem, hβ0no⟩ := hno
    obtain ⟨β, ⟨hβord, ⟨hβmem, hβno⟩, hβmin⟩, _⟩ :=
      ordinal_least_pred hZF BadW hBadW ⟨β₀, ordinal_mem hZF (ordinal_suc hZF hlamord) hβ0mem, hβ0mem, fun ⟨w, r, h1, h2, h3⟩ => hβ0no w r h1 h2 h3⟩
    obtain ⟨vβ, hvβ, hvβu⟩ := isV_exists_uniq hZF hβord
    obtain ⟨rβ, hWrβ, _⟩ := hWatt.1.1 β hβmem
    obtain ⟨g, hrg, hGg⟩ := hWatt.2 β rβ hWrβ
    have hgg : graph E g β := restrict_graph hZF hWatt.1 ((ordinal_suc hZF hlamord).1 β hβmem) hrg
    have hgood : GoodF β g := by
      refine ⟨hβord, hgg, fun γ hγβ => ?_⟩
      have hγmem : E γ (suc hZF lam) := (ordinal_suc hZF hlamord).1 β hβmem γ hγβ
      have hγlam : E γ lam := by
        rw [mem_suc hZF] at hβmem
        rcases hβmem with hβlam | rfl
        · exact hlamord.1 β hβlam γ hγβ
        · exact hγβ
      have hγgood : ∃ w r, isV E γ w ∧ val E W γ r ∧ isWO E w r := by
        by_contra hno'
        rcases hβmin γ (ordinal_mem hZF hβord hγβ) ⟨hγmem, hno'⟩ with rfl | hlt
        · exact E_irrefl hZF β hγβ
        · exact E_asymm hZF hγβ hlt
      obtain ⟨w, r, hw, hWr, hwo⟩ := hγgood
      obtain ⟨τ, ⟨iso, hiso⟩, _⟩ := wo_iso_ordinal hZF hwo
      exact ⟨w, r, τ, iso, hw, (restrict_val hZF hrg).mpr ⟨hγβ, hWr⟩, hwo, hiso, hμ_bound γ w r τ iso hγlam hw hwo hiso⟩
    rcases hGg with ⟨β', vβ', hgood', hvβ', hrβspec⟩ | ⟨hno', _⟩
    · have hβeq : β' = β := zf_ext hZF (fun x => ⟨fun hx => by obtain ⟨y, hy, _⟩ := hgood'.2.1.1 x hx; exact graph_val_dom hZF hgg hy,
        fun hx => by obtain ⟨y, hy, _⟩ := hgg.1 x hx; exact graph_val_dom hZF hgood'.2.1 hy⟩)
      rw [hβeq] at hvβ' hrβspec
      have hveq : vβ' = vβ := hvβu vβ' hvβ'
      rw [hveq] at hrβspec
      exact hβno ⟨vβ, rβ, hvβ, hWrβ, hstep_wo β g vβ rβ hgood hvβ hrβspec⟩
    · exact hno' ⟨β, hgood⟩
  obtain ⟨w, r, hw, _, hwo⟩ := hall_W lam ((mem_suc hZF).mpr (Or.inr rfl))
  have hweq : w = v_lam := (isV_exists_uniq hZF hlamord).choose_spec.2 w hw |>.trans
    ((isV_exists_uniq hZF hlamord).choose_spec.2 v_lam hv_lam).symm
  subst hweq
  exact hv_lam_no (wellOrderable_of_isWO hZF hwo)

-- If every V_α is well-orderable, then choiceInModel holds
lemma V_wo_imp_choice (hZF : modelsZF E)
    (hVWO : ∀ α v, ordinal E α → isV E α v → wellOrderable E v) : choiceInModel E := by
  intro a hne
  obtain ⟨α, v, hα, hv, hun_in⟩ := exists_V_mem hZF (un hZF a)
  obtain ⟨α', v', hα', hv', hv_sub⟩ : ∃ α' v', ordinal E α' ∧ isV E α' v' ∧ sub E (un hZF a) v' := by
    obtain ⟨δ, w, hδα, hw, hun_sub⟩ := (mem_isV hZF hα hv).mp hun_in
    exact ⟨δ, w, ordinal_mem hZF hα hδα, hw, hun_sub⟩
  obtain ⟨δ, hδord, ι, hgι, hrι, hiι⟩ := hVWO α' v' hα' hv'
  let ChoiceR : M → M → Prop := fun x y =>
    E y x ∧ ∃ u, val E ι y u ∧ ∀ y', E y' x → ∀ u', val E ι y' u' → u = u' ∨ E u u'
  have hChoiceR : Definable E 2 (fun v => ChoiceR (v 0) (v 1)) := by
    have hι1 : Definable E 3 (fun w => val E ι (w 1) (w 2)) :=
      ((def_val.rel3 3 1 2).fixLast ι).iff (fun w => by simp [Fin.snoc]; rfl)
    have hι2 : Definable E 5 (fun u => val E ι (u 3) (u 4)) :=
      ((def_val.rel3 5 3 4).fixLast ι).iff (fun u => by simp [Fin.snoc]; rfl)
    have hall : Definable E 3 (fun w => ∀ y', E y' (w 0) → ∀ u', val E ι y' u' → w 2 = u' ∨ E (w 2) u') :=
      ((Definable.mem 3 0).imp ((hι2.imp ((Definable.eq 2 4).or (Definable.mem 2 4))).all.iff
        (fun u => by simp [Fin.snoc]; rfl))).all.iff (fun w => by simp [Fin.snoc]; rfl)
    have hEx : Definable E 2 (fun v => ∃ u, val E ι (v 1) u ∧ ∀ y', E y' (v 0) → ∀ u', val E ι y' u' → u = u' ∨ E u u') :=
      (hι1.and hall).ex.iff (fun v => by simp [Fin.snoc])
    exact ((Definable.mem 1 0).and hEx).iff (fun v => by simp [ChoiceR])
  have hChoice_fun : ∀ x, E x a → ∃! y, ChoiceR x y := by
    intro x hxa
    have hx_sub : sub E x v' := fun y hy => hv_sub y ((mem_un hZF).mpr ⟨x, hxa, hy⟩)
    obtain ⟨imgs, himgs⟩ := zf_repl hZF (fun y u => val E ι y u)
      (((def_val.rel3 2 0 1).fixLast ι).iff (fun v => by simp [Fin.snoc])) x (fun y hy => hgι.1 y (hx_sub y hy))
    obtain ⟨y₀, hy0x⟩ := hne x hxa
    obtain ⟨u₀, hu0, _⟩ := hgι.1 y₀ (hx_sub y₀ hy0x)
    have himgs_ord : ∀ u, E u imgs → ordinal E u := fun u hu => by
      obtain ⟨y, _, hyu⟩ := (himgs u).mp hu
      exact ordinal_mem hZF hδord (hrι y u hyu)
    obtain ⟨u_min, ⟨humin, hmin⟩, _⟩ := ordinal_least hZF himgs_ord ⟨u₀, (himgs u₀).mpr ⟨y₀, hy0x, hu0⟩⟩
    obtain ⟨y, hyx, hιyu⟩ := (himgs u_min).mp humin
    refine ⟨y, ⟨hyx, u_min, hιyu, fun y' hy'x u' hιy'u' => hmin u' ((himgs u').mpr ⟨y', hy'x, hιy'u'⟩)⟩, ?_⟩
    rintro y' ⟨hy'x, u', hιy'u', hmin'⟩
    rcases hmin' y hyx u_min hιyu with rfl | hlt
    · exact hiι y' y u' hιy'u' hιyu
    · rcases hmin u' ((himgs u').mpr ⟨y', hy'x, hιy'u'⟩) with heq | hlt'
      · exact (E_irrefl hZF u' (heq ▸ hlt)).elim
      · exact (E_asymm hZF hlt hlt').elim
  obtain ⟨f, hgf, hvf⟩ := zf_repl_graph hZF ChoiceR hChoiceR a hChoice_fun
  exact ⟨f, hgf, fun x y hxy => ((hvf x y).mp hxy).2.1⟩

end Part2

end OMA.P_mo_489972

theorem OMA.solution : type_of% @OMA.S_mo_489972.main := by
  intro M E hZF hTruss
  exact OMA.P_mo_489972.V_wo_imp_choice hZF (fun _ _ hα hv =>
    OMA.P_mo_489972.pow_wo_imp_V_wo hZF (fun _ hκ =>
      OMA.P_mo_489972.restrictedTruss_imp_pow_wo hZF hTruss hκ) hα hv)
