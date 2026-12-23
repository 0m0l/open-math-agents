import OMAStatements.S_mo_438198
import Mathlib

-- Problem: mo-438198
-- Upstream: https://mathoverflow.net/questions/438198
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_438198
namespace OMA.Aux_mo_438198
variable {A R : Type}

abbrev groupOf (D : CommRingData A) : AddCommGroup A where
  zero := D.zero
  add := D.add
  neg := D.neg
  add_assoc := D.add_assoc
  add_comm := D.add_comm
  zero_add := D.zero_add
  add_zero x := (D.add_comm _ _).trans (D.zero_add x)
  neg_add_cancel x := (D.add_comm _ _).trans (D.add_neg x)
  nsmul := rNsmul D
  zsmul := fun i x => match i with
    | .ofNat m => rNsmul D m x
    | .negSucc m => D.neg (rNsmul D (m+1) x)

lemma firstPart : 
    -- (1) Integral injectivity from p-torsion-freeness: if R is p-torsion-free,
    -- then TruncPoly R n r is p-torsion-free, and any additive map from
    -- TruncPoly R n r into a ring A (modulo an ideal power I^r) that is
    -- injective after inverting p is already integrally injective.
    (∀ {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
        (p n r : Nat) (I : A → Prop) (φ : TruncPoly R n r → A),
        PTorsionFree RR p →
        (∀ P Q, φ (polyAdd RR P Q) = RA.add (φ P) (φ Q)) →
        (∀ P, φ (polyNeg RR P) = RA.neg (φ P)) →
        (∀ P, (∃ k, IdealPow RA I r (rNsmul RA (p ^ k) (φ P))) →
          ∃ k, polyNsmul RR (p ^ k) P = polyZero RR n r) →
        ∀ P Q, IdealPow RA I r (RA.add (φ P) (RA.neg (φ Q))) → P = Q) := by
  intro R A RR RA p n r I φ ht ha hn hi P Q h
  let _ := groupOf RR
  obtain ⟨k, hk⟩ := hi (polyAdd RR P (polyNeg RR Q)) ⟨0, by
    rw [ha, hn, pow_zero]
    simpa only [rNsmul, RA.zero_add] using h⟩
  funext i
  have he := congrFun hk i
  change (p ^ k : ℕ) • (P i + -Q i) = 0 at he
  suffices P i + -Q i = 0 by exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  clear hk
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', mul_smul] at he
    exact ih (ht _ he)

variable (D : CommRingData A)
lemma mz (a : A) : D.mul a D.zero = D.zero := by
  let _ := groupOf D
  have h := D.left_distrib a D.zero D.zero
  rw [D.zero_add] at h
  exact add_left_cancel (a := D.mul a D.zero) (h.symm.trans (add_zero _).symm)

lemma dist (a b c : A) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

lemma scale (m : ℕ) (a b : A) :
    rNsmul D m (D.mul a b) = D.mul a (rNsmul D m b) := by
  induction m with
  | zero => exact (mz D a).symm
  | succ m ih => rw [rNsmul, ih, rNsmul, D.left_distrib]

variable {D} {I : A → Prop} {k l : ℕ} {a b : A}

lemma imul (a : A) (hb : IdealPow D I k b) : IdealPow D I k (D.mul a b) := by
  induction hb with
  | zero_pow => exact .zero_pow _
  | zero_mem => rw [mz]; exact .zero_mem _
  | add_mem _ _ h g => rw [D.left_distrib]; exact .add_mem h g
  | @mul_step k x y hx _ ih =>
    rw [← D.mul_assoc, D.mul_comm a x, D.mul_assoc]
    exact .mul_step hx ih

lemma prodI (ha : IdealPow D I k a) (hb : IdealPow D I l b) :
    IdealPow D I (l + k) (D.mul a b) := by
  induction ha with
  | zero_pow => exact imul _ hb
  | zero_mem => rw [D.mul_comm, mz]; exact .zero_mem _
  | add_mem _ _ h g => rw [dist]; exact .add_mem h g
  | mul_step hx _ ih => rw [D.mul_assoc]; exact .mul_step hx ih

variable {B : CommRingData R} {s : RingHomData B D} {n : ℕ} {X : Fin n → A}

lemma baseMul (x : R) (h : HomogGen B D s X k b) :
    HomogGen B D s X k (D.mul (s.toFun x) b) := by
  induction h with
  | deg_zero y => rw [← s.map_mul]; exact .deg_zero _
  | zero_mem => rw [mz]; exact .zero_mem _
  | add_mem _ _ u v => rw [D.left_distrib]; exact .add_mem u v
  | mul_var j _ ih =>
    rw [← D.mul_assoc, D.mul_comm (s.toFun x), D.mul_assoc]
    exact .mul_var j ih

lemma prodH (ha : HomogGen B D s X k a) (hb : HomogGen B D s X l b) :
    HomogGen B D s X (l + k) (D.mul a b) := by
  induction ha with
  | deg_zero x => exact baseMul x hb
  | zero_mem => rw [D.mul_comm, mz]; exact .zero_mem _
  | add_mem _ _ u v => rw [dist]; exact .add_mem u v
  | mul_var j _ ih => rw [D.mul_assoc]; exact .mul_var j ih

lemma inI (hx : ∀ j, I (X j)) (ha : HomogGen B D s X k a) : IdealPow D I k a := by
  induction ha with
  | deg_zero => exact .zero_pow _
  | zero_mem => exact .zero_mem _
  | add_mem _ _ u v => exact .add_mem u v
  | mul_var j _ ih => exact .mul_step (hx j) ih

lemma inS (ha : HomogGen B D s X k a) : SubalgGen B D s X a := by
  induction ha with
  | deg_zero => exact .of_base _
  | zero_mem => rw [← s.map_zero]; exact .of_base _
  | add_mem _ _ u v => exact .add_mem u v
  | mul_var j _ ih => exact .mul_mem (.of_var j) ih

lemma scaleProd (D : CommRingData A) (u v : ℕ) (a b : A) :
    rNsmul D (u*v) (D.mul a b) = D.mul (rNsmul D u a) (rNsmul D v b) := by
  let _ := groupOf D
  change (u*v) • D.mul a b = _
  rw [mul_smul]
  change rNsmul D u (rNsmul D v (D.mul a b)) = _
  rw [scale, D.mul_comm a, scale, D.mul_comm]

lemma scaleAdd (D : CommRingData A) (u : ℕ) (a b : A) :
    rNsmul D u (D.add a b) = D.add (rNsmul D u a) (rNsmul D u b) := by
  let _ := groupOf D
  exact smul_add u a b

lemma secondPart : 
    (∀ {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
        (θ : RingHomData RA RR) (s : RingHomData RR RA)
        {n : Nat} (X : Fin n → A) (p c : Nat),
        (∀ a : R, θ.toFun (s.toFun a) = a) →
        (∀ j : Fin n, θ.toFun (X j) = RR.zero) →
        (∀ x : A, θ.toFun x = RR.zero →
          ∃ m y, HomogGen RR RA s X 1 m ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) 2 y ∧
            rNsmul RA (p ^ c) x = RA.add m y) →
        (∀ (k : Nat) (x : A),
          IdealPow RA (fun a => θ.toFun a = RR.zero) k x →
          ∃ m y, HomogGen RR RA s X k m ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) (k + 1) y ∧
            rNsmul RA (p ^ (k * c)) x = RA.add m y) ∧
        (∀ (r : Nat) (z : A), 1 ≤ r →
          ∃ w y, SubalgGen RR RA s X w ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) r y ∧
            rNsmul RA (p ^ (c * (r * (r - 1) / 2))) z = RA.add w y)) := by
  intro R A B D θ s n X p c hs hx hc
  let _ := groupOf D
  let I := fun a => θ.toFun a = B.zero
  have graded : ∀ k x, IdealPow D I k x →
      ∃ m y, HomogGen B D s X k m ∧ IdealPow D I (k+1) y ∧
        rNsmul D (p^(k*c)) x = D.add m y := by
    intro k x h
    induction h with
    | zero_pow x =>
      let m := s.toFun (θ.toFun x)
      have hi : I (D.add x (D.neg m)) := by
        unfold I
        rw [θ.map_add, show θ.toFun x = θ.toFun m from (hs _).symm,
          ← θ.map_add, D.add_neg, θ.map_zero]
      refine ⟨m, D.add x (D.neg m), .deg_zero _, ?_, ?_⟩
      · have ht := IdealPow.mul_step hi (IdealPow.zero_pow D.one (R := D))
        rwa [D.mul_comm, D.one_mul] at ht
      · rw [zero_mul, pow_zero, show rNsmul D 1 x = x from D.zero_add x,
          D.add_comm x, ← D.add_assoc, D.add_neg, D.zero_add]
    | zero_mem k =>
      refine ⟨_, _, .zero_mem _, .zero_mem _, ?_⟩
      rw [D.zero_add]
      exact smul_zero (p^(k*c))
    | add_mem _ _ h g =>
      obtain ⟨m,y,hm,hy,e⟩ := h
      obtain ⟨u,v,hu,hv,f⟩ := g
      refine ⟨_, _, .add_mem hm hu, .add_mem hy hv, ?_⟩
      rw [scaleAdd, e, f]
      exact add_add_add_comm m y u v
    | @mul_step k a b ha hb ih =>
      obtain ⟨m,y,hm,hy,e⟩ := hc a ha
      obtain ⟨u,v,hu,hv,f⟩ := ih
      have hv' : IdealPow D I k (rNsmul D (p^(k*c)) b) := by
        generalize p^(k*c) = t
        induction t with
        | zero => exact .zero_mem _
        | succ t ih => exact .add_mem ih hb
      have h1 := prodI (inI (I := I) hx hm) hv
      have h2 := prodI hy hv'
      refine ⟨_, _, prodH hm hu, .add_mem h1 h2, ?_⟩
      rw [Nat.succ_mul, Nat.add_comm, pow_add, scaleProd, e, dist, f,
        D.left_distrib, D.add_assoc]
  refine ⟨graded, ?_⟩
  intro r z _
  rw [← Nat.choose_two_right]
  suffices ∀ t : ℕ, ∃ w y, SubalgGen B D s X w ∧ IdealPow D I t y ∧
      rNsmul D (p^(c * t.choose 2)) z = D.add w y from this r
  intro t
  induction t with
  | zero =>
    refine ⟨_, z, .of_base B.zero, .zero_pow _, ?_⟩
    rw [s.map_zero, D.zero_add]
    exact D.zero_add _
  | succ t ih =>
    obtain ⟨w,y,hw,hy,e⟩ := ih
    obtain ⟨m,v,hm,hv,f⟩ := graded t y hy
    have hw' : SubalgGen B D s X (rNsmul D (p^(t*c)) w) := by
      generalize p^(t*c) = j
      induction j with
      | zero => rw [rNsmul, ← s.map_zero]; exact .of_base _
      | succ j ih => exact .add_mem ih hw
    refine ⟨_, _, .add_mem hw' (inS hm), hv, ?_⟩
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, Nat.mul_comm c t, pow_add]
    change (p^(t*c) * p^(c * t.choose 2)) • z = _
    rw [mul_smul]
    change rNsmul D (p^(t*c)) (rNsmul D (p^(c * t.choose 2)) z) = _
    rw [e, scaleAdd, f, D.add_assoc]

end OMA.Aux_mo_438198

open OMA.Aux_mo_438198

theorem OMA.solution : type_of% @OMA.S_mo_438198.main := by
  refine ⟨firstPart, secondPart, ?_, ?_, ?_, ?_⟩
  · intro R A B D θ s n r X p c φ hr ht hs hx hc ha hn hi
    exact ⟨firstPart B D p n r _ φ ht ha hn hi,
      fun z => (secondPart B D θ s X p c hs hx hc).2 r z hr⟩
  · intro h
    exact Bool.noConfusion (h true rfl)
  · intro x
    exact ⟨1, by cases x <;> rfl⟩
  · exact ⟨true, false, rfl, by decide⟩
