import OMAStatements.S_mo_471060

namespace OMA.S_mo_471060
open FirstOrder FirstOrder.Language
variable {L : Sig} {A B : Model L}

def pull {X Y : Type} (f : X → Y) : (s : List ℕ) → Env Y s → Env X s
  | [], _ => ()
  | _ :: s, E => (fun t => E.1 (f ∘ t), pull f s E.2)

theorem transport (e : L.Embedding A.D B.D) (onto : Function.Surjective e)
    {n : ℕ} {s : List ℕ} (p : Form L n s) (v : Fin n → A.D) (E : Env B.D s) :
    sat A p v (pull e s E) ↔ sat B p (e ∘ v) E := by
  induction p with
  | eq a b => simp only [sat, HomClass.realize_term, e.injective.eq_iff]
  | atom p t =>
    simp only [sat, HomClass.realize_term]
    exact (e.map_rel' p (fun j => (t j).realize v)).symm
  | top t =>
    simp only [sat, pull, HomClass.realize_term]
    rfl
  | pop k p ih => exact ih v E.2
  | neg p ih => exact not_congr (ih v E)
  | disj p q ih jh => exact or_congr (ih v E) (jh v E)
  | sub t p ih =>
    simp only [sat, HomClass.realize_term]
    exact ih (fun j => (t j).realize v) E
  | allI p ih =>
    have hc (a : A.D) : e ∘ Fin.cons a v = Fin.cons (e a) (e ∘ v) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [sat, ih, hc]
    exact (onto.forall (p := fun a => sat B p (Fin.cons a (e ∘ v)) E)).symm
  | allR k p ih =>
    simp only [sat]
    constructor
    · intro h P
      exact (ih v (P, E)).mp (h (fun t => P (e ∘ t)))
    · intro h P
      let Q : (Fin k → B.D) → Prop := fun w => ∃ t, e ∘ t = w ∧ P t
      have he : (fun t => Q (e ∘ t)) = P := by
        funext t
        apply propext
        constructor
        · rintro ⟨u, hu, hpu⟩
          have : u = t := funext fun i => e.injective (congrFun hu i)
          exact this ▸ hpu
        · exact fun ht => ⟨t, rfl, ht⟩
      have hq := (ih v (Q, E)).mpr (h Q)
      simp only [pull, he] at hq
      exact hq

theorem fol_agree {S : Frag L} (e : L.Embedding A.D B.D)
    (h : Weak (A := A) (B := B) (FOL L ∪ S) e) (p : Test L) (hp : p ∈ FOL L)
    (a : Fin p.y → A.D) : Agree (A := A) (B := B) e p a := by
  intro u
  by_cases hu : p.holds B (e ∘ u) (e ∘ a)
  · exact h p (.inl hp) a ⟨_, hu⟩ u
  · let q : Test L := ⟨p.x, p.y, .neg p.body⟩
    have hq : q ∈ FOL L := hp
    exact not_iff_not.mp (h q (.inl hq) a ⟨e ∘ u, hu⟩ u)

def code (p : Form L 0 []) : Test L :=
  ⟨2, 0, .disj (.neg (.eq (.var 0) (.var 1))) (.sub Fin.elim0 p)⟩

theorem readCode (M : Model L) (p : Form L 0 []) (v : Fin 2 → M.D) :
    sat M (code p).body v () ↔ v 0 ≠ v 1 ∨ sat M p Fin.elim0 () := by
  have he : (fun i : Fin 0 => (Fin.elim0 i : L.Term (Fin 2)).realize v) =
      (Fin.elim0 : Fin 0 → M.D) := funext fun i => Fin.elim0 i
  simp only [code, sat, Term.realize, he, ne_eq]

theorem code_mem (p : Form L 0 []) : code p ∈ S0 L := by
  intro A B e
  constructor
  · intro h q hq a
    rcases hq with hf | hs
    · exact fol_agree (A := A) (B := B) e h q hf a
    have heq : q = code p := hs
    subst q
    by_cases onto : Function.Surjective e
    · intro u
      have ha : e ∘ Fin.append u a = Fin.append (e ∘ u) (e ∘ a) := by
        funext i
        cases i using Fin.addCases <;> simp
      unfold Test.holds
      rw [← ha]
      exact transport (A := A) (B := B) e onto (code p).body (Fin.append u a) ()
    · apply h (code p) (.inr rfl) a
      unfold Function.Surjective at onto
      push Not at onto
      obtain ⟨b, hb⟩ := onto
      obtain ⟨c⟩ := A.inhabitedD
      refine ⟨![e c, b], ?_⟩
      apply (readCode B p _).mpr
      left
      exact hb c
  · exact fun h q hq a _ => h q hq a

theorem express {S : Frag L} (hs : S0 L ⊆ S) (C : Set (Model L))
    (p : Form L 0 []) (hp : ∀ M : Model L, M ∈ C ↔ sat M p Fin.elim0 ()) :
    Elementary S C := by
  refine ⟨.allI (.allI (code p).body), .allI (.allI (.base _ (.inr (hs (code_mem p))))), ?_⟩
  intro M
  rw [hp]
  change sat M p Fin.elim0 () ↔ ∀ a b : M.D,
    sat M (code p).body (Fin.cons b (Fin.cons a Fin.elim0)) ()
  constructor
  · exact fun h a b => (readCode M p _).mpr (.inr h)
  · intro h
    obtain ⟨a⟩ := M.inhabitedD
    exact ((readCode M p _).mp (h a a)).resolve_left (fun hn => hn rfl)

end OMA.S_mo_471060

open OMA.S_mo_471060

theorem OMA.solution : type_of% @OMA.S_mo_471060.main := by
  intro L C
  constructor
  · rintro ⟨p, _, hp⟩
    exact express (S := Sinfty L) (fun q hq => ⟨{q}, hq, rfl⟩) C p hp
  · rintro ⟨p, _, hp⟩
    exact express (Set.Subset.rfl) C p hp
