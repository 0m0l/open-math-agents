import OMAStatements.S_mo_373894
import Mathlib

open OMA.S_mo_373894

namespace OMA.P_mo_373894
variable {r s : Nat}
lemma addR (mu : SymBilin r s) (u v w : Fin r → Int) :
    mu.eval u (vecAdd v w) = vecAdd (mu.eval u v) (mu.eval u w) := by
  rw [mu.symm u, mu.add_left, mu.symm v u, mu.symm w u]
lemma smulR (mu : SymBilin r s) (c : Int) (u v : Fin r → Int) :
    mu.eval u (vecSmul c v) = vecSmul c (mu.eval u v) := by
  rw [mu.symm u, mu.smul_left, mu.symm v u]
lemma zeroL (mu : SymBilin r s) (v : Fin r → Int) :
    mu.eval (vecZero r) v = vecZero s := by
  have h := mu.smul_left 0 v v
  have h1 : vecSmul 0 v = vecZero r := by funext i; simp [vecSmul,vecZero]
  have h2 : vecSmul 0 (mu.eval v v) = vecZero s := by funext i; simp [vecSmul,vecZero]
  rw [h1,h2] at h
  exact h
lemma zeroR (mu : SymBilin r s) (v : Fin r → Int) :
    mu.eval v (vecZero r) = vecZero s := by rw [mu.symm, zeroL]
lemma comm (mu : SymBilin r s) (x y : LocalAlg r s) :
    algMul mu x y = algMul mu y x := by
  simp only [algMul, Prod.mk.injEq]
  rw [mu.symm x.2.1 y.2.1]
  refine ⟨mul_comm .., ?_, ?_⟩ <;> funext i <;> simp [vecAdd, vecSmul] <;> ring
lemma assoc (mu : SymBilin r s) (x y z : LocalAlg r s) :
    algMul mu (algMul mu x y) z = algMul mu x (algMul mu y z) := by
  simp only [algMul, Prod.mk.injEq, mu.add_left, mu.smul_left, addR, smulR]
  refine ⟨by ring, ?_, ?_⟩ <;> funext i <;> simp [vecAdd, vecSmul] <;> ring
lemma unit (mu : SymBilin r s) (x : LocalAlg r s) :
    algMul mu (algOne r s) x = x := by
  rcases x with ⟨a,u,w⟩
  simp [algMul, algOne, zeroL, vecAdd, vecSmul, vecZero]
  all_goals constructor <;> funext i <;> simp [vecAdd,vecSmul,vecZero]
lemma cube (mu : SymBilin r s) (x : LocalAlg r s) :
    algMul mu (algMul mu x x) x = algZero r s ↔ x.1 = 0 := by
  constructor
  · intro h
    have h' := congrArg Prod.fst h
    change x.1 * x.1 * x.1 = 0 at h'
    simpa [mul_eq_zero] using h'
  · intro h
    rcases x with ⟨a,u,w⟩
    change a = 0 at h
    subst a
    simp [algMul, algZero, vecSmul, vecAdd, vecZero, zeroL, zeroR,
      show (fun _ : Fin r => (0 : Int)) = vecZero r from rfl]
    all_goals
      have h0 : vecAdd (vecSmul 0 u) (vecSmul 0 u) = vecZero r := by
        funext i; simp [vecAdd,vecSmul,vecZero]
      rw [h0, zeroL]
      constructor <;> funext i <;> simp [vecAdd,vecSmul,vecZero]

def U (u : Fin r → Int) : LocalAlg r s := (0,u,vecZero s)
def W (w : Fin s → Int) : LocalAlg r s := (0,vecZero r,w)
lemma addUW (x : LocalAlg r s) (hx : x.1 = 0) :
    algAdd (U x.2.1) (W x.2.2) = x := by
  rcases x with ⟨a,u,w⟩
  change a = 0 at hx
  subst a
  simp [algAdd,U,W,vecAdd,vecZero]
  all_goals constructor <;> funext i <;> simp [vecAdd,vecZero]
lemma prodUW (mu : SymBilin r s) (x y : LocalAlg r s)
    (hx : x.1 = 0) (hy : y.1 = 0) :
    algMul mu x y = W (mu.eval x.2.1 y.2.1) := by
  simp [algMul,W,hx,hy,vecAdd,vecSmul,vecZero]
  all_goals constructor <;> funext i <;> simp [vecAdd,vecSmul,vecZero]
variable {mu nu : SymBilin r s}
lemma radical (f : LocalAlgIso mu nu) (x : LocalAlg r s) (hx : x.1 = 0) :
    (f.toFun x).1 = 0 := by
  have h := congrArg f.toFun ((cube mu x).2 hx)
  rw [f.map_mul, f.map_mul, f.map_zero] at h
  exact (cube nu _).1 h
lemma pure (f : LocalAlgIso mu nu) (hm : IsGeneratedByBilin mu) (w : Fin s → Int) :
    f.toFun (W w) = W (f.toFun (W w)).2.2 := by
  have hp : ∀ w : Fin s → Int, (f.toFun (W w) : LocalAlg r s).2.1 = vecZero r := by
    apply hm
    · change (f.toFun (algZero r s)).2.1 = vecZero r
      rw [f.map_zero]; rfl
    · intro a b ha hb
      have h : W (vecAdd a b) = algAdd (W a : LocalAlg r s) (W b) := by
        simp [W,algAdd,vecAdd,vecZero]
        all_goals rfl
      rw [h, f.map_add]
      change vecAdd (f.toFun (W a)).2.1 (f.toFun (W b)).2.1 = vecZero r
      rw [ha,hb]
      rfl
    · intro a ha
      have h : algAdd (W a : LocalAlg r s) (W (vecSmul (-1) a)) = algZero r s := by
        simp [W,algAdd,algZero,vecAdd,vecSmul,vecZero]
        all_goals exact ⟨rfl, by funext i; simp [vecAdd,vecSmul,vecZero]⟩
      have q := congrArg (fun x : LocalAlg r s => (f.toFun x).2.1) h
      rw [show (f.toFun (algAdd (W a) (W (vecSmul (-1) a)))).2.1 =
        (algAdd (f.toFun (W a)) (f.toFun (W (vecSmul (-1) a)))).2.1 from congrArg (fun x => x.2.1) (f.map_add ..),
        show (f.toFun (algZero r s)).2.1 = vecZero r from congrArg (fun x => x.2.1) f.map_zero] at q
      change vecAdd (f.toFun (W a)).2.1 (f.toFun (W (vecSmul (-1) a))).2.1 = vecZero r at q
      funext i
      have qi := congrFun q i
      simpa [ha,vecAdd,vecZero] using qi
    · intro u v
      have h := f.map_mul (U u) (U v)
      rw [prodUW mu _ _ rfl rfl, prodUW nu _ _ (radical f _ rfl) (radical f _ rfl)] at h
      exact congrArg (fun x => x.2.1) h
  exact Prod.ext (radical f _ rfl) (Prod.ext (hp w) rfl)
def inverse (f : LocalAlgIso mu nu) : LocalAlgIso nu mu where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_zero := by
    have h := congrArg f.invFun f.map_zero
    rw [f.left_inv] at h
    exact h.symm
  map_one := by
    have h := congrArg f.invFun f.map_one
    rw [f.left_inv] at h
    exact h.symm
  map_add x y := by
    have h := congrArg f.invFun (f.map_add (f.invFun x) (f.invFun y))
    rw [f.left_inv, f.right_inv, f.right_inv] at h
    exact h.symm
  map_mul x y := by
    have h := congrArg f.invFun (f.map_mul (f.invFun x) (f.invFun y))
    rw [f.left_inv, f.right_inv, f.right_inv] at h
    exact h.symm
lemma gcomp (f : LocalAlgIso mu nu) (hn : IsGeneratedByBilin nu) (u : Fin r → Int) :
    (f.invFun (U (f.toFun (U u)).2.1)).2.1 = u := by
  have h := congrArg (fun x : LocalAlg r s => (f.invFun x).2.1)
    (addUW (f.toFun (U u)) (radical f _ rfl))
  have hh := (inverse f).map_add (U (f.toFun (U u)).2.1) (W (f.toFun (U u)).2.2)
  simp only [inverse] at hh
  rw [hh, f.left_inv] at h
  have p := pure (inverse f) hn (f.toFun (U u)).2.2
  simp only [inverse] at p
  rw [p] at h
  funext i
  have hi := congrFun h i
  simpa [algAdd,vecAdd,vecZero,W,U] using hi
lemma intertwine (f : LocalAlgIso mu nu) (hm : IsGeneratedByBilin mu) (hn : IsGeneratedByBilin nu) :
    ∃ (g : (Fin r → Int) → (Fin r → Int)) (h : (Fin s → Int) → (Fin s → Int)),
      g (vecZero r) = vecZero r ∧ (∀ u v, g u = g v → u = v) ∧
      (∀ v, ∃ u, g u = v) ∧ h (vecZero s) = vecZero s ∧
      (∀ a b, h a = h b → a = b) ∧
      ∀ u v, h (mu.eval u v) = nu.eval (g u) (g v) := by
  refine ⟨fun u => (f.toFun (U u)).2.1, fun w => (f.toFun (W w)).2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun x => x.2.1) f.map_zero
  · intro u v h
    change (f.toFun (U u)).2.1 = (f.toFun (U v)).2.1 at h
    rw [← gcomp f hn u, ← gcomp f hn v, h]
  · intro v
    exact ⟨(f.invFun (U v)).2.1, gcomp (inverse f) hm v⟩
  · exact congrArg (fun x => x.2.2) f.map_zero
  · intro a b h
    change (f.toFun (W a)).2.2 = (f.toFun (W b)).2.2 at h
    have q : f.toFun (W a) = f.toFun (W b) := by
      rw [pure f hm a, pure f hm b, h]
    have q' := congrArg f.invFun q
    rw [f.left_inv, f.left_inv] at q'
    exact congrArg (fun x => x.2.2) q'
  · intro u v
    have h := f.map_mul (U u) (U v)
    rw [prodUW mu _ _ rfl rfl, prodUW nu _ _ (radical f _ rfl) (radical f _ rfl)] at h
    exact congrArg (fun x => x.2.2) h

def m0 : SymBilin 3 3 where
  eval := mu0Eval
  symm u v := by funext i; fin_cases i <;> simp [mu0Eval] <;> ring
  add_left u v w := by funext i; fin_cases i <;> simp [mu0Eval,vecAdd] <;> ring
  smul_left c u v := by funext i; fin_cases i <;> simp [mu0Eval,vecSmul] <;> ring
def m1 : SymBilin 3 3 where
  eval := mu1Eval
  symm u v := by funext i; fin_cases i <;> simp [mu1Eval] <;> ring
  add_left u v w := by funext i; fin_cases i <;> simp [mu1Eval,vecAdd] <;> ring
  smul_left c u v := by funext i; fin_cases i <;> simp [mu1Eval,vecSmul] <;> ring
lemma gen0 : IsGeneratedByBilin m0 := by
  intro P hz ha hn he w
  have h : w = vecAdd (m0.eval ![w 0,w 1,0] ![1,0,0]) (m0.eval ![0,w 2,0] ![0,1,0]) := by
    funext i; fin_cases i <;> simp [m0,mu0Eval,vecAdd]
  rw [h]
  exact ha _ _ (he _ _) (he _ _)
lemma gen1 : IsGeneratedByBilin m1 := by
  intro P hz ha hn he w
  have h : w = m1.eval w ![1,0,0] := by
    funext i; fin_cases i <;> simp [m1,mu1Eval]
  rw [h]
  exact he _ _
lemma noniso : ¬ Nonempty (LocalAlgIso m0 m1) := by
  rintro ⟨f⟩
  obtain ⟨g,h,g0,gi,gs,h0,hi,hh⟩ := intertwine f gen0 gen1
  let u : Fin 3 → Int := ![0,0,1]
  have e : m0.eval u u = vecZero 3 := by
    funext i; fin_cases i <;> simp [m0,mu0Eval,u,vecZero]
  have q := hh u u
  rw [e,h0] at q
  have z := congrFun q 0
  change 0 = g u 0 * g u 0 + g u 1 * g u 1 + g u 2 * g u 2 at z
  have a : g u 0 = 0 := by
    have h : g u 0 * g u 0 = 0 := by nlinarith [sq_nonneg (g u 0), sq_nonneg (g u 1), sq_nonneg (g u 2)]
    simpa only [mul_eq_zero, or_self] using h
  have b : g u 1 = 0 := by
    have h : g u 1 * g u 1 = 0 := by nlinarith [sq_nonneg (g u 0), sq_nonneg (g u 1), sq_nonneg (g u 2)]
    simpa only [mul_eq_zero, or_self] using h
  have c : g u 2 = 0 := by
    have h : g u 2 * g u 2 = 0 := by nlinarith [sq_nonneg (g u 0), sq_nonneg (g u 1), sq_nonneg (g u 2)]
    simpa only [mul_eq_zero, or_self] using h
  have eq : g u = g (vecZero 3) := by
    rw [g0]; funext i; fin_cases i <;> assumption
  have bad := congrFun (gi u _ eq) 2
  change (1 : Int) = 0 at bad
  omega
end OMA.P_mo_373894

open OMA.P_mo_373894

theorem OMA.solution : type_of% @OMA.S_mo_373894.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r s mu
    exact ⟨comm mu, assoc mu, unit mu, cube mu⟩
  · intro r s mu nu hm hn f
    exact ⟨radical f, intertwine f hm hn⟩
  · intro r s hr hs hn h
    have br : r ≤ 4 := by omega
    have bs : s ≤ 4 := by omega
    interval_cases r <;> interval_cases s <;> norm_num [poonenBound,sym2Dim] at *
  · decide
  · intro n hn
    let r := n - 4
    have hr : r ≥ 3 := by omega
    have hd : 2 * sym2Dim r = r * (r + 1) := by
      unfold sym2Dim
      have h : (r * (r+1)) % 2 = 0 := by
        rw [Nat.mul_mod]
        have hcases : r % 2 = 0 ∨ r % 2 = 1 := by omega
        rcases hcases with h0 | h1
        · simp [h0]
        · have h2 : (r+1) % 2 = 0 := by omega
          simp [h2]
      omega
    refine ⟨r,3,by omega,by decide,by omega,?_,?_⟩
    · nlinarith
    · unfold poonenBound
      have hd' : (2 : Int) * (sym2Dim r : Int) = (r : Int) * ((r : Int)+1) := by exact_mod_cast hd
      have hr' : (r : Int) ≥ 3 := by exact_mod_cast hr
      have hp := mul_nonneg (show (r : Int) - 3 ≥ 0 by omega) (show (r : Int) + 6 ≥ 0 by omega)
      change (3 : Int) * ((sym2Dim r : Int) - 3) - ((r : Int) * r - 1) ≥ 1
      nlinarith only [hd', hp]
  · intro m hm
    have hd : sym2Dim (2*m) = m*(2*m+1) := by
      unfold sym2Dim
      rw [mul_assoc, Nat.mul_comm 2, Nat.mul_comm (m * (2 * m + 1)) 2]
      omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hd]; nlinarith
    · unfold poonenBound
      rw [hd]
      push_cast
      ring
  · exact ⟨m0,m1,rfl,rfl,gen0,gen1,noniso⟩
