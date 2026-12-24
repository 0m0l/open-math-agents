import OMAStatements.S_mo_471127
import Mathlib

open OMA.S_mo_471127

namespace OMA.P_mo_471127

def ag (A : RawAbGrp) (h : IsAbGrp A) : AddCommGroup A.car := by
  letI : Add A.car := ⟨A.add⟩
  letI : Zero A.car := ⟨A.zero⟩
  letI : Neg A.car := ⟨A.neg⟩
  exact { AddGroup.ofLeftAxioms h.add_assoc h.zero_add
    (fun x => (h.add_comm _ _).trans (h.add_neg x)) with add_comm := h.add_comm }

def reflIso (G : RawGrp) : GrpIso G G :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def symmIso {G H : RawGrp} (s : GrpIso G H) : GrpIso H G :=
  ⟨s.invFun, s.toFun, s.right_inv, s.left_inv, fun x y => by
    have e := s.map_mul (s.invFun x) (s.invFun y)
    rw [s.right_inv, s.right_inv] at e
    rw [← e, s.left_inv]⟩

def transIso {G H K : RawGrp} (s : GrpIso G H) (t : GrpIso H K) : GrpIso G K :=
  ⟨t.toFun ∘ s.toFun, s.invFun ∘ t.invFun,
    fun x => by simp only [Function.comp_apply, t.left_inv, s.left_inv],
    fun x => by simp only [Function.comp_apply, s.right_inv, t.right_inv],
    fun x y => by simp only [Function.comp_apply, s.map_mul, t.map_mul]⟩

theorem grefl (G : RawGrp) (A : RawAbGrp) (h : IsAbGrp A)
    (v : G.car → G.car → G.car → A.car) : GaugeEquiv G A v v := by
  letI := ag A h
  refine ⟨fun _ _ => A.zero, ?_⟩
  intro a b c
  change v a b c - v a b c = (0 - 0) + (0 - 0)
  abel

theorem gsymm (G : RawGrp) (A : RawAbGrp) (h : IsAbGrp A) {u v : G.car → G.car → G.car → A.car}
    (e : GaugeEquiv G A u v) : GaugeEquiv G A v u := by
  letI := ag A h
  obtain ⟨f, hf⟩ := e
  refine ⟨fun a b => A.neg (f a b), ?_⟩
  intro a b c
  have E := hf a b c
  change v a b c - u a b c = (f b c - f (G.mul a b) c) + (f a (G.mul b c) - f a b) at E
  change u a b c - v a b c = (-f b c - -f (G.mul a b) c) + (-f a (G.mul b c) - -f a b)
  calc
    _ = -(v a b c - u a b c) := by abel
    _ = _ := by rw [E]; abel

theorem gtrans (G : RawGrp) (A : RawAbGrp) (h : IsAbGrp A) {u v w : G.car → G.car → G.car → A.car}
    (e : GaugeEquiv G A u v) (e' : GaugeEquiv G A v w) : GaugeEquiv G A u w := by
  letI := ag A h
  obtain ⟨f, hf⟩ := e
  obtain ⟨g, hg⟩ := e'
  refine ⟨fun a b => A.add (f a b) (g a b), ?_⟩
  intro a b c
  have E := hf a b c
  have F := hg a b c
  change v a b c - u a b c = (f b c - f (G.mul a b) c) + (f a (G.mul b c) - f a b) at E
  change w a b c - v a b c = (g b c - g (G.mul a b) c) + (g a (G.mul b c) - g a b) at F
  change w a b c - u a b c = ((f b c + g b c) - (f (G.mul a b) c + g (G.mul a b) c)) +
    ((f a (G.mul b c) + g a (G.mul b c)) - (f a b + g a b))
  calc
    _ = (v a b c - u a b c) + (w a b c - v a b c) := by abel
    _ = _ := by rw [E, F]; abel

theorem gpull {G H : RawGrp} {A : RawAbGrp} (s : GrpIso G H)
    {u v : H.car → H.car → H.car → A.car} (h : GaugeEquiv H A u v) :
    GaugeEquiv G A (pullback3 s.toFun u) (pullback3 s.toFun v) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun a b => f (s.toFun a) (s.toFun b), ?_⟩
  intro a b c
  simpa only [pullback3, coboundary, s.map_mul] using hf (s.toFun a) (s.toFun b) (s.toFun c)

theorem traceEq (n : Nat) (hn : 0 < n) (A : RawAbGrp) (h : IsAbGrp A)
    (u v : Fin n → Fin n → Fin n → A.car)
    (e : GaugeEquiv (cyclicGrp n hn) A u v) :
    cyclicTrace n hn A u = cyclicTrace n hn A v := by
  letI := ag A h
  obtain ⟨f, hf⟩ := e
  let j (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩
  let F (k : Nat) : A.car := f (j k) (j 1) - f (j 1) (j k)
  have m (k : Nat) : (cyclicGrp n hn).mul (j 1) (j k) = j (k+1) := by
    apply Fin.ext
    change ((1 % n) + (k % n)) % n = (k+1) % n
    rw [← Nat.add_mod, Nat.add_comm]
  have m' (k : Nat) : (cyclicGrp n hn).mul (j k) (j 1) = j (k+1) := by
    apply Fin.ext
    change ((k % n) + (1 % n)) % n = (k+1) % n
    rw [← Nat.add_mod]
  have step (k : Nat) : v (j 1) (j k) (j 1) - u (j 1) (j k) (j 1) = F k - F (k+1) := by
    have E := hf (j 1) (j k) (j 1)
    change _ = (f (j k) (j 1) - f ((cyclicGrp n hn).mul (j 1) (j k)) (j 1)) +
      (f (j 1) ((cyclicGrp n hn).mul (j k) (j 1)) - f (j 1) (j k)) at E
    rw [m, m'] at E
    change v (j 1) (j k) (j 1) - u (j 1) (j k) (j 1) = _ at E
    rw [E]
    dsimp [F]
    abel
  let U := abFinSum A (fun k => u (j 1) (j k) (j 1))
  let V := abFinSum A (fun k => v (j 1) (j k) (j 1))
  have H (k : Nat) : V k - U k = F 0 - F k := by
    induction k with
    | zero =>
      change (0 : A.car) - 0 = F 0 - F 0
      abel
    | succ k ih =>
      change (V k + v (j 1) (j k) (j 1)) - (U k + u (j 1) (j k) (j 1)) = _
      calc
        _ = (V k - U k) + (v (j 1) (j k) (j 1) - u (j 1) (j k) (j 1)) := by abel
        _ = _ := by rw [ih, step]; abel
  have jn : j n = j 0 := by
    apply Fin.ext
    change n % n = 0 % n
    simp
  have E := H n
  have EF : F n = F 0 := by simp only [F, jn]
  rw [EF, sub_self] at E
  exact (sub_eq_zero.mp E).symm

theorem valid2a : IsValidPointedFusion vecZ2Triv := by
  constructor
  · constructor <;> decide
  · unfold IsThreeCocycle
    decide

theorem valid2b : IsValidPointedFusion vecZ2Semion := by
  constructor
  · constructor <;> decide
  · unfold IsThreeCocycle
    decide

theorem valid5a : IsValidPointedFusion vecZ5_1 := by
  constructor
  · constructor <;> decide
  · unfold IsThreeCocycle
    decide

theorem valid5b : IsValidPointedFusion vecZ5_4 := by
  constructor
  · constructor <;> decide
  · unfold IsThreeCocycle
    decide

def iso5 : GrpIso vecZ5_1.G vecZ5_4.G :=
  ⟨fun a => ⟨2*a.val % 5, by omega⟩, fun a => ⟨3*a.val % 5, by omega⟩,
    by decide, by decide, by decide⟩

theorem sep5 : MonoidalEquiv vecZ5_1 vecZ5_4 := by
  refine ⟨iso5, fun a b => ⟨3*a.val*((2*b.val)/5)%5, by omega⟩, ?_⟩
  decide

end OMA.P_mo_471127

open OMA.P_mo_471127

theorem OMA.solution : type_of% @OMA.S_mo_471127.main := by
  have h2 : IsAbGrp (cyclicAbGrp 2 (by decide)) := by constructor <;> decide
  have h5 : IsAbGrp (cyclicAbGrp 5 (by decide)) := by constructor <;> decide
  have ng2 : ¬ GaugeEquiv vecZ2Triv.G _ vecZ2Triv.ω vecZ2Semion.ω := by
    intro H
    have E := traceEq 2 (by decide) _ h2 _ _ H
    exact (by decide : cyclicTrace 2 (by decide) _ vecZ2Triv.ω ≠ cyclicTrace 2 (by decide) _ vecZ2Semion.ω) E
  have ng5 : ¬ GaugeEquiv vecZ5_1.G _ vecZ5_1.ω vecZ5_4.ω := by
    intro H
    have E := traceEq 5 (by decide) _ h5 _ _ H
    exact (by decide : cyclicTrace 5 (by decide) _ vecZ5_1.ω ≠ cyclicTrace 5 (by decide) _ vecZ5_4.ω) E
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, traceEq⟩
    · intro G A h
      exact ⟨fun w => grefl G A h w, fun _ _ => gsymm G A h, fun _ _ _ => gtrans G A h⟩
    · intro A h
      refine ⟨?_, ?_, ?_⟩
      · intro C
        exact ⟨reflIso C.G, grefl C.G A h C.ω⟩
      · intro C D H
        obtain ⟨s, e⟩ := H
        refine ⟨symmIso s, ?_⟩
        have E := gpull (symmIso s) (gsymm C.G A h e)
        have eq : pullback3 (symmIso s).toFun (pullback3 s.toFun D.ω) = D.ω := by
          funext a b c
          simp only [symmIso, pullback3, s.right_inv]
        rw [eq] at E
        exact E
      · intro C D E H J
        obtain ⟨s, e⟩ := H
        obtain ⟨t, f⟩ := J
        exact ⟨transIso s t, gtrans C.G A h e (gpull s f)⟩
    · exact fun A => ⟨fun C => ⟨reflIso C.G⟩, fun _ _ ⟨s⟩ => ⟨symmIso s⟩,
        fun _ _ _ ⟨s⟩ ⟨t⟩ => ⟨transIso s t⟩⟩
    · exact fun G _ _ _ e => ⟨reflIso G, e⟩
    · exact fun _ _ _ ⟨s, _⟩ => ⟨s⟩
  · refine ⟨valid2a, valid2b, ⟨reflIso _⟩, ?_, ng2, valid5a, valid5b, sep5, ng5⟩
    intro ⟨s, e⟩
    have H : ∀ a : Fin 2, s.toFun a = a := by
      have inj : Function.Injective s.toFun := fun x y H => by
        simpa only [s.left_inv] using congrArg s.invFun H
      have m := s.map_mul (0 : Fin 2) 0
      have z : s.toFun (0 : Fin 2) = 0 := by
        change s.toFun 0 = ⟨((s.toFun 0).val + (s.toFun 0).val)%2, by omega⟩ at m
        have E := congrArg Fin.val m
        have L := (s.toFun (0 : Fin 2)).isLt
        apply Fin.ext
        dsimp at E ⊢
        omega
      have o : s.toFun (1 : Fin 2) = 1 := by
        have ne : s.toFun (1 : Fin 2) ≠ 0 := by
          intro H
          have := inj (H.trans z.symm)
          contradiction
        apply Fin.ext
        have L := (s.toFun (1 : Fin 2)).isLt
        have E : (s.toFun (1 : Fin 2)).val ≠ 0 := fun E => ne (Fin.ext E)
        change (s.toFun (1 : Fin 2)).val = 1
        omega
      intro a
      fin_cases a
      · exact z
      · exact o
    apply ng2
    have eq : pullback3 s.toFun vecZ2Semion.ω = vecZ2Semion.ω := by
      funext a b c
      simp only [pullback3, H]
    rw [eq] at e
    exact e
