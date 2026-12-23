import OMAStatements.S_mo_374118
import Mathlib

open OMA.S_mo_374118

namespace OMA.P_mo_374118

lemma code (f : Nat → Nat) (n : Nat) : ∃ c d, ∀ i < n, godelBeta c d i = f i := by
  let l := List.ofFn (fun i : Fin n => f i)
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, ?_⟩
  intro i hi
  have H := Nat.beta_unbeta_coe l ⟨i, by simpa [l] using hi⟩
  simpa [Nat.beta, godelBeta, Nat.add_comm, l] using H

def recF (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => g x
  | n+1 => h x n (recF g h x n)

lemma rec_iff (g h x y z) : PrimRecRel g h x y z ↔ z = recF g h x y := by
  constructor
  · rintro ⟨c,d,h0,hs,hz⟩
    have H : ∀ i ≤ y, godelBeta c d i = recF g h x i := by
      intro i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih => intro hi; rw [hs i (by omega), ih (by omega), recF]
    exact hz.symm.trans (H y le_rfl)
  · rintro rfl
    obtain ⟨c,d,H⟩ := code (recF g h x) (y+1)
    refine ⟨c,d,H 0 (by omega), ?_, H y (by omega)⟩
    intro i hi
    rw [H (i+1) (by omega), H i (by omega), recF]

lemma exp_iff (x y z) : ExpRel x y z ↔ z = x^y := by
  change PrimRecRel (fun _ => 1) (fun x _ v => v*x) x y z ↔ _
  rw [rec_iff]
  have H : recF (fun _ => 1) (fun x _ v => v*x) x y = x^y := by
    induction y with
    | zero => rfl
    | succ y ih => rw [recF, ih, pow_succ]
  rw [H]

def lift (n : Nat) : BaseTerm → BaseTerm
  | .var i => .var (n+i)
  | .zero => .zero
  | .succ t => .succ (lift n t)
  | .add a b => .add (lift n a) (lift n b)
  | .mul a b => .mul (lift n a) (lift n b)

@[simp] lemma lift_zero (ρ t) : evalBaseTerm ρ (lift 0 t) = evalBaseTerm ρ t := by
  induction t <;> simp_all [lift, evalBaseTerm]

@[simp] lemma lift_cons (ρ v n t) :
    evalBaseTerm (consEnv v ρ) (lift (n+1) t) = evalBaseTerm ρ (lift n t) := by
  induction t <;> simp_all [lift, evalBaseTerm, Nat.succ_add, consEnv]

def ex (f : BaseFormula) : BaseFormula := .imp (.all (.imp f .bot)) .bot
def conj (f g : BaseFormula) : BaseFormula := .imp (.imp f (.imp g .bot)) .bot

@[simp] lemma ev_ex (ρ f) : evalBaseFormula ρ (ex f) ↔ ∃ v, evalBaseFormula (consEnv v ρ) f := by
  classical
  simp [ex, evalBaseFormula, not_forall]

@[simp] lemma ev_conj (ρ f g) : evalBaseFormula ρ (conj f g) ↔ evalBaseFormula ρ f ∧ evalBaseFormula ρ g := by
  classical
  simp [conj, evalBaseFormula]

def less (a b : BaseTerm) : BaseFormula :=
  ex (.eq (.add (lift 1 a) (.succ (.var 0))) (lift 1 b))

@[simp] lemma ev_less (ρ a b) : evalBaseFormula ρ (less a b) ↔ evalBaseTerm ρ a < evalBaseTerm ρ b := by
  simp [less, evalBaseFormula, evalBaseTerm, consEnv]
  constructor
  · rintro ⟨v,h⟩; omega
  · intro h; exact ⟨evalBaseTerm ρ b - evalBaseTerm ρ a - 1, by omega⟩

def modulus (d i : BaseTerm) : BaseTerm := .succ (.mul (.succ i) d)

def betaF (c d i r : BaseTerm) : BaseFormula :=
  conj (less r (modulus d i))
    (ex (.eq (lift 1 c) (.add (.mul (.var 0) (lift 1 (modulus d i))) (lift 1 r))))

@[simp] lemma ev_beta (ρ c d i r) :
    evalBaseFormula ρ (betaF c d i r) ↔ godelBeta (evalBaseTerm ρ c) (evalBaseTerm ρ d) (evalBaseTerm ρ i) = evalBaseTerm ρ r := by
  simp only [betaF, ev_conj, ev_less, ev_ex, lift_cons, lift_zero, modulus, evalBaseFormula, evalBaseTerm, consEnv, godelBeta, Nat.add_comm 1]
  constructor
  · rintro ⟨hlt,q,hq⟩
    rw [hq]
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hlt]
  · intro h
    rw [← h]
    refine ⟨Nat.mod_lt _ (by omega), evalBaseTerm ρ c / ((evalBaseTerm ρ i + 1) * evalBaseTerm ρ d + 1), ?_⟩
    simpa only [Nat.mul_comm] using (Nat.div_add_mod (evalBaseTerm ρ c) ((evalBaseTerm ρ i + 1) * evalBaseTerm ρ d + 1)).symm

def powF (x y z : BaseTerm) : BaseFormula :=
  ex (ex (conj (betaF (.var 1) (.var 0) .zero (.succ .zero))
    (conj (.all (.all (.all (.imp (less (.var 2) (lift 5 y))
      (.imp (betaF (.var 4) (.var 3) (.var 2) (.var 1))
        (.imp (betaF (.var 4) (.var 3) (.succ (.var 2)) (.var 0))
          (.eq (.var 0) (.mul (.var 1) (lift 5 x)))))))))
      (betaF (.var 1) (.var 0) (lift 2 y) (lift 2 z)))))

@[simp] lemma ev_pow (ρ x y z) :
    evalBaseFormula ρ (powF x y z) ↔ evalBaseTerm ρ z = evalBaseTerm ρ x ^ evalBaseTerm ρ y := by
  rw [← exp_iff]
  simp only [powF, ev_ex, ev_conj, ev_beta, evalBaseFormula, ev_less, evalBaseTerm, consEnv, lift_cons, lift_zero]
  constructor
  · rintro ⟨c,d,h0,hs,hz⟩
    exact ⟨c,d,h0,fun i hi => hs i _ _ hi rfl rfl,hz⟩
  · rintro ⟨c,d,h0,hs,hz⟩
    exact ⟨c,d,h0,fun i a b hi ha hb => hb.symm.trans ((hs i hi).trans (congrArg (fun t => t * evalBaseTerm ρ x) ha)), hz⟩

def graph (n : Nat) : ExtTerm → BaseTerm → BaseFormula
  | .var i, z => .eq z (.var (n+i))
  | .zero, z => .eq z .zero
  | .succ t, z => ex (conj (graph (n+1) t (.var 0)) (.eq (lift 1 z) (.succ (.var 0))))
  | .add a b, z => ex (ex (conj (graph (n+1+1) a (.var 1)) (conj (graph (n+1+1) b (.var 0)) (.eq (lift 2 z) (.add (.var 1) (.var 0))))))
  | .mul a b, z => ex (ex (conj (graph (n+1+1) a (.var 1)) (conj (graph (n+1+1) b (.var 0)) (.eq (lift 2 z) (.mul (.var 1) (.var 0))))))
  | .exp a b, z => ex (ex (conj (graph (n+1+1) a (.var 1)) (conj (graph (n+1+1) b (.var 0)) (powF (.var 1) (.var 0) (lift 2 z)))))

@[simp] lemma env_shift (ρ : Nat → Nat) (v n : Nat) :
    (fun i => consEnv v ρ (n+1+i)) = fun i => ρ (n+i) := by
  funext i
  rw [show n+1+i = (n+i)+1 by omega]
  rfl

@[simp] lemma env_zero (ρ : Nat → Nat) (v : Nat) : consEnv v ρ 0 = v := rfl
@[simp] lemma env_one (ρ : Nat → Nat) (v : Nat) : consEnv v ρ 1 = ρ 0 := rfl

@[simp] lemma ev_graph (n ρ t z) :
    evalBaseFormula ρ (graph n t z) ↔ evalBaseTerm ρ z = evalExtTerm (fun i => ρ (n+i)) t := by
  induction t generalizing n ρ z <;>
    simp only [graph, ev_ex, ev_conj, ev_pow, evalBaseFormula, evalBaseTerm, evalExtTerm, lift_cons, lift_zero, *, env_shift, env_zero, env_one] <;> simp

def tr : ExtFormula → BaseFormula
  | .eq a b => ex (conj (graph 1 a (.var 0)) (graph 1 b (.var 0)))
  | .bot => .bot
  | .imp a b => .imp (tr a) (tr b)
  | .all a => .all (tr a)

lemma ev_tr (ρ f) : evalExtFormula ρ f ↔ evalBaseFormula ρ (tr f) := by
  induction f generalizing ρ <;> simp only [tr, evalBaseFormula, evalExtFormula, ev_ex, ev_conj, ev_graph, evalBaseTerm, env_shift, env_zero, *] <;> simp

end OMA.P_mo_374118

open OMA.P_mo_374118

theorem OMA.solution : type_of% @OMA.S_mo_374118.main := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,exp_iff⟩,⟨?_,?_,?_,⟨tr,ev_tr,?_,?_⟩⟩,⟨?_,?_,?_,?_⟩⟩
  · intro l
    obtain ⟨c,d,H⟩ := code (fun i => l[i]!) l.length
    exact ⟨c,d,fun i hi => by simpa [getElem!_pos l i hi] using H i hi⟩
  · intro c d n v
    obtain ⟨c',d',H⟩ := code (fun i => if i ≤ n then godelBeta c d i else v) (n+2)
    exact ⟨c',d',fun i hi => by simpa [hi] using H i (by omega),by simpa using H (n+1) (by omega)⟩
  · simp [exp_iff]
  · simp [exp_iff]
  · intro x y z w h
    rw [exp_iff] at h ⊢
    simp [h, pow_succ]
  · simp [rec_iff]
  · simp [rec_iff, recF]
  · simp [rec_iff, recF]
  · intro ρ
    rw [← ev_tr]
    simp [expBaseAxiom, evalExtFormula, evalExtTerm, consEnv]
  · intro ρ
    rw [← ev_tr]
    simp [expStepAxiom, evalExtFormula, evalExtTerm, consEnv, pow_succ]
  · intro x y z h
    have H : y = 0 ∨ y = 1 := by omega
    rcases H with rfl | rfl <;> simp [BadExpRel]
  · simp [BadExpRel]
  · simp [NonFuncRel]
  · exact ⟨1,2,by simp [NonFuncRel],by simp [NonFuncRel],by decide⟩
