import OMAStatements.S_mo_373102
import Mathlib

-- Problem: mo-373102
-- Upstream: https://mathoverflow.net/questions/373102
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_373102
namespace OMA.Aux_mo_373102

instance (N : ZModule) : Zero N.Carrier := ⟨N.zero⟩
instance (N : ZModule) : Add N.Carrier := ⟨N.add⟩

instance (N : ZModule) : AddCommMonoid N.Carrier where
  zero := N.zero
  add := N.add
  add_assoc := N.add_assoc
  add_comm := N.add_comm
  zero_add := N.zero_add
  add_zero a := (N.add_comm a N.zero).trans (N.zero_add a)
  nsmul := nsmulRec

lemma sumMap {A B I : Type} [AddCommMonoid A] [AddCommMonoid B] [Fintype I]
    (F : A → B) (hz : F 0 = 0) (ha : ∀ a b, F (a + b) = F a + F b) (v : I → A) :
    F (∑ i, v i) = ∑ i, F (v i) :=
  map_sum (show A →+ B from ⟨⟨F, hz⟩, ha⟩) v Finset.univ

lemma zeroMap {Z : Type} {N : ZModule} {L : H0 Z → N.Carrier}
    (hl : IsZLinear L) : L 0 = 0 := by
  have h := hl.2 0 0
  simp only [zero_mul, N.zero_smul] at h
  exact h

lemma sumEq (n : ℕ) (v : Fin n → ℕ) : sumNat n v = ∑ i, v i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat, ih, Fin.sum_univ_castSucc]
    rfl

variable {m n k : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k)

def row (h : H0 (FiberProd f g)) (x : Fin m) : H0 (Fin n) :=
  fun y => if e : f x = g y then h ⟨(x,y), e⟩ else 0

def delta {r : ℕ} (x : Fin r) : H0 (Fin r) := fun z => if x = z then 1 else 0

lemma splitRows (h : H0 (FiberProd f g)) :
    (∑ x, kunnethMap f g (delta x) (row f g h x)) = h := by
  funext p
  rcases p with ⟨⟨x,y⟩,e⟩
  change f x = g y at e
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp [kunnethMap, delta, row, e]
  · intro b _ hb
    simp [kunnethMap, delta, hb]
  · simp

end OMA.Aux_mo_373102

open OMA.Aux_mo_373102

theorem OMA.solution : type_of% @OMA.S_mo_373102.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n k f g
    constructor
    · intro a φ ψ
      funext p
      simp only [kunnethMap, pullbackAct, p.property]
      ring
    intro N β hb
    obtain ⟨b₁,b₂,c₁,c₂,bal⟩ := hb
    let L := fun h : H0 (FiberProd f g) => ∑ x, β (delta x) (row f g h x)
    refine ⟨L, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro h j
      change _ = L h + L j
      unfold L
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      refine Eq.trans ?_ (b₂ (delta x) (row f g h x) (row f g j x))
      congr 1
      funext y
      simp only [row]
      split <;> simp
    · intro c h
      unfold L
      rw [sumMap (N.smul c) (N.smul_zero c) (N.smul_add c)]
      apply Finset.sum_congr rfl
      intro x _
      rw [← c₂]
      congr 1
      funext y
      simp only [row]
      split <;> simp
    · intro φ ψ
      let v := fun x z => φ x * delta x z
      have hv : ∑ x, v x = φ := by
        funext z
        simp [Finset.sum_apply, v, delta]
      have hz : IsZLinear (N := N) (fun u => β u ψ) :=
        ⟨fun a b => b₁ a b ψ, fun c a => c₁ c a ψ⟩
      calc
        L (kunnethMap f g φ ψ) = ∑ x, β (v x) ψ := by
          apply Finset.sum_congr rfl
          intro x _
          have hr : row f g (kunnethMap f g φ ψ) x =
              fun y => φ x * pullbackAct g (delta (f x)) ψ y := by
            funext y
            by_cases e : f x = g y <;> simp [row, kunnethMap, pullbackAct, delta, e]
          have hd : pullbackAct f (delta (f x)) (delta x) = delta x := by
            funext z
            by_cases e : x = z <;> simp [pullbackAct, delta, e]
          unfold v
          rw [hr, c₂, ← bal, hd, c₁]
        _ = β φ ψ := by
          exact (sumMap (fun u => β u ψ) (zeroMap hz) hz.1 v).symm.trans
            (congrArg (fun u => β u ψ) hv)
    · intro T ht fac h
      exact (congrArg T (splitRows f g h).symm).trans
        ((sumMap T (zeroMap ht) ht.1 _).trans
          (Finset.sum_congr rfl fun x _ => fac (delta x) (row f g h x)))
  · intro m n k f g
    simp only [countFin, sumEq, decide_eq_true_eq]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
    apply Finset.sum_congr rfl
    intro x _
    simp [eq_comm]
  · exact ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => false,
      ⟨⟨((),()), rfl⟩⟩, fun p => Bool.noConfusion p.property⟩
