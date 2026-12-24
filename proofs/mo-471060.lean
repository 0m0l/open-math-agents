import OMAStatements.S_mo_471060
import Mathlib

namespace OMA_H_C
open FirstOrder FirstOrder.Language OMA.S_mo_471060

def pull {D E : Type} (f : D → E) : (r : List ℕ) → Env E r → Env D r
  | [], _ => ()
  | _ :: r, X => (fun t => X.1 (f ∘ t), pull f r X.2)

theorem invariant {L : Sig} {A B : Model L} (e : L.Embedding A.D B.D)
    (hs : Function.Surjective e) {n r} (p : Form L n r)
    (v : Fin n → A.D) (X : Env B.D r) :
    sat A p v (pull e r X) ↔ sat B p (e ∘ v) X := by
  induction p with
  | eq a b => simp only [sat, HomClass.realize_term e, e.injective.eq_iff]
  | atom R t => simpa [sat, ← HomClass.realize_term, Function.comp_def] using
      (e.map_rel R (fun j => (t j).realize v)).symm
  | top t => simp [sat, pull, ← HomClass.realize_term, Function.comp_def]
  | pop k p ih => exact ih v X.2
  | neg p ih => simpa only [sat] using not_congr (ih v X)
  | disj p q ih jq => exact or_congr (ih v X) (jq v X)
  | sub t p ih =>
      simp only [sat, HomClass.realize_term e]
      exact ih (fun j => (t j).realize v) X
  | allI p ih =>
      simp only [sat]
      have hc (a : A.D) : e ∘ Fin.cons a v = Fin.cons (e a) (e ∘ v) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
      constructor
      · intro h b
        obtain ⟨a, rfl⟩ := hs b
        rw [← hc]
        exact (ih _ X).mp (h a)
      · intro h a
        apply (ih _ X).mpr
        rw [hc]
        exact h (e a)
  | allR k p ih =>
      simp only [sat]
      constructor
      · intro h P
        exact (ih v (P, X)).mp (h (fun t => P (e ∘ t)))
      · intro h P
        let Q : (Fin k → B.D) → Prop := fun t => ∃ s : Fin k → A.D, e ∘ s = t ∧ P s
        have hQ : (fun t : Fin k → A.D => Q (e ∘ t)) = P := by
          funext t
          apply propext
          constructor
          · rintro ⟨s, hst, hp⟩
            have : s = t := funext fun i => e.injective (congrFun hst i)
            simpa [this] using hp
          · intro hp
            exact ⟨t, rfl, hp⟩
        have hh := (ih v (Q, X)).mpr (h Q)
        change sat A p v ((fun t => Q (e ∘ t)), pull e _ X) at hh
        rwa [hQ] at hh

def guard {L : Sig} {n : ℕ} (p : Form L n []) : Form L (n+2) [] :=
  .disj (.neg (.eq (.var (Fin.natAdd n (0 : Fin 2))) (.var (Fin.natAdd n (1 : Fin 2)))))
    (.sub (fun j => .var (Fin.castAdd 2 j)) p)

def test {L : Sig} {n : ℕ} (p : Form L n []) : Test L :=
  ⟨n+2, 0, .sub (fun i => .var (Fin.castAdd 0 i)) (guard p)⟩

theorem test_mem {L : Sig} {n : ℕ} (p : Form L n []) : test p ∈ S0 L := by
  classical
  change Enforcing {test p}
  intro A B e
  constructor
  · intro hw q hq a
    rcases hq with hf | hp
    · by_cases hex : ∃ v : Fin q.x → B.D, q.holds B v (e ∘ a)
      · exact hw q (Or.inl hf) a hex
      · intro u
        let nq : Test L := ⟨q.x, q.y, .neg q.body⟩
        have hmem : nq ∈ FOL L := hf
        obtain ⟨b⟩ := B.inhabitedD
        have hn (v : Fin q.x → B.D) : nq.holds B v (e ∘ a) := fun h => hex ⟨v, h⟩
        have ha : ¬ q.holds A u a :=
          (hw nq (Or.inl hmem) a ⟨fun _ => b, hn _⟩ u).mpr (hn _)
        exact iff_of_false ha (fun h => hex ⟨e ∘ u, h⟩)
    · have hq' : q = test p := hp
      subst q
      by_cases hb : ∃ b c : B.D, b ≠ c
      · obtain ⟨b, c, hbc⟩ := hb
        apply hw (test p) (Or.inr rfl) a
        refine ⟨Fin.append (fun _ => b) (Fin.cons b (fun _ => c)), Or.inl ?_⟩
        let u : Fin (n+2) → B.D := Fin.append (fun _ => b) (Fin.cons b (fun _ => c))
        let w : Fin 0 → B.D := e ∘ a
        change Fin.append u w (Fin.castAdd 0 (Fin.natAdd n (0 : Fin 2))) ≠
          Fin.append u w (Fin.castAdd 0 (Fin.natAdd n (1 : Fin 2)))
        rw [Fin.append_left, Fin.append_left]
        unfold u
        rw [Fin.append_right, Fin.append_right]
        exact hbc
      · obtain ⟨a₀⟩ := A.inhabitedD
        have hs : Function.Surjective e := fun b =>
          ⟨a₀, by by_contra h; exact hb ⟨_, _, h⟩⟩
        intro u
        unfold Test.holds
        have hv : e ∘ Fin.append u a = Fin.append (e ∘ u) (e ∘ a) := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def]
        rw [← hv]
        exact invariant e hs (test p).body _ ()
  · intro h q hq a _
    exact h q hq a

theorem replace {L : Sig} {n : ℕ} (p : Form L n []) :
    ∃ q : Form L n [], Gen (S0 L) q ∧
      ∀ (M : Model L) (v : Fin n → M.D), sat M q v () ↔ sat M p v () := by
  let t : Fin ((n+2)+0) → L.Term (Fin (n+1)) :=
    fun i => .var (Fin.append (fun j : Fin n => j.succ) (fun _ : Fin 2 => 0) (Fin.cast (Nat.add_zero _) i))
  refine ⟨.allI (.sub t (test p).body), .allI (.sub t (.base _ (Or.inr (test_mem p)))), ?_⟩
  intro M v
  have he (a : M.D) :
      sat M (.sub t (test p).body) (Fin.cons a v) () ↔ sat M p v () := by
    have h (j : Fin n) : (t (Fin.castAdd 0 (Fin.castAdd 2 j))).realize (Fin.cons a v) = v j := by
      simp [t, Term.realize, show Fin.cast (Nat.add_zero (n+2)) (Fin.castAdd 0 (Fin.castAdd 2 j)) = Fin.castAdd 2 j from rfl]
    have hg (j : Fin 2) : (t (Fin.castAdd 0 (Fin.natAdd n j))).realize (Fin.cons a v) = a := by
      simp [t, Term.realize, show Fin.cast (Nat.add_zero (n+2)) (Fin.castAdd 0 (Fin.natAdd n j)) = Fin.natAdd n j from rfl]
    simpa only [test, guard, sat, Term.realize, h, hg, not_true_eq_false, false_or]
  change (∀ a, sat M (.sub t (test p).body) (Fin.cons a v) ()) ↔ _
  obtain ⟨a⟩ := M.inhabitedD
  exact ⟨fun h => (he a).mp (h a), fun h b => (he b).mpr h⟩

theorem transfer {L : Sig} {S : Frag L} {n : ℕ} {p : Form L n []} (h : Gen S p) :
    ∃ q : Form L n [], Gen (S0 L) q ∧
      ∀ (M : Model L) (v : Fin n → M.D), sat M q v () ↔ sat M p v () := by
  induction h with
  | base p _ => exact replace p.body
  | neg _ ih =>
      obtain ⟨q, hq, e⟩ := ih
      exact ⟨_, .neg hq, fun M v => not_congr (e M v)⟩
  | disj _ _ ih jh =>
      obtain ⟨q, hq, e⟩ := ih
      obtain ⟨r, hr, f⟩ := jh
      exact ⟨_, .disj hq hr, fun M v => or_congr (e M v) (f M v)⟩
  | sub t _ ih =>
      obtain ⟨q, hq, e⟩ := ih
      exact ⟨_, .sub t hq, fun M v => e M _⟩
  | allI _ ih =>
      obtain ⟨q, hq, e⟩ := ih
      exact ⟨_, .allI hq, fun M v => forall_congr' (fun a => e M (Fin.cons a v))⟩

theorem mono {L : Sig} {S T : Frag L} (h : S ⊆ T) {n : ℕ}
    {p : Form L n []} (hp : Gen S p) : Gen T p := by
  induction hp with
  | base p hp => exact .base p (hp.imp id (fun hh => h hh))
  | neg _ ih => exact .neg ih
  | disj _ _ ih jh => exact .disj ih jh
  | sub t _ ih => exact .sub t ih
  | allI _ ih => exact .allI ih

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_471060.main := by
  intro L C
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, OMA_H_C.mono (S := OMA.S_mo_471060.S0 L) (T := OMA.S_mo_471060.Sinfty L) (by intro q hq; exact ⟨{q}, hq, rfl⟩) hp, h⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, e⟩ := OMA_H_C.transfer hp
    exact ⟨q, hq, fun M => (h M).trans (e M _).symm⟩
