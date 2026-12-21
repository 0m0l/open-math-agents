import OMAStatements.S_mo_103984
import Mathlib

-- Problem: mo-103984
-- Upstream: https://mathoverflow.net/questions/103984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_103984
open OMA.S_mo_103984
variable {G A : Type} [Group G] [CommGroup A] {n : ℕ} (D E : TransferData G A n)

lemma unique {a : G} {i j : Fin n} (h : D.K (a * (D.T i)⁻¹))
    (l : D.K (a * (D.T j)⁻¹)) : i = j := by
  apply D.coset_unique
  simpa [mul_assoc] using D.mul_mem (D.inv_mem h) l

lemma fixed (g : G) (i : Fin n) : D.K (D.T i * g * (D.T i)⁻¹) ↔ D.act g i = i := by
  exact ⟨unique D (D.act_spec g i), fun h => by simpa only [h] using D.act_spec g i⟩

lemma act1 (i : Fin n) : D.act 1 i = i :=
  (fixed D _ _).mp (by simpa using D.one_mem)

lemma actmul (g h : G) (i : Fin n) : D.act (g*h) i = D.act h (D.act g i) := by
  apply unique D (D.act_spec _ _)
  simpa [mul_assoc] using D.mul_mem (D.act_spec g i) (D.act_spec h (D.act g i))

lemma mono (g : G) : IsMonomialMat (inducedMonomial D g) := by
  change (∀ i j, D.act g i = D.act g j → i = j) ∧ Function.Surjective (D.act g)
  constructor
  · intro i j h
    simpa [← actmul, act1] using congrArg (D.act g⁻¹) h
  · exact fun j => ⟨D.act g⁻¹ j, by simp [← actmul, act1]⟩

omit [CommGroup A] in
lemma extM {M N : MonomialMat A n} (p : ∀ i, M.perm i = N.perm i)
    (q : ∀ i, M.diag i = N.diag i) : M = N := by
  cases M
  cases N
  congr <;> exact funext (by assumption)

lemma mu1 : D.μ 1 = 1 := by
  have h := D.μ_mul D.one_mem D.one_mem
  rw [one_mul] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

lemma rep1 : inducedMonomial D 1 = monomialOne := by
  refine extM (act1 D) ?_
  intro i
  simp [inducedMonomial, monomialOne, cocycle, act1, mu1]

lemma rep (g h : G) : inducedMonomial D (g*h) =
    monomialMul (inducedMonomial D g) (inducedMonomial D h) := by
  refine extM (actmul D g h) ?_
  intro i
  simpa [inducedMonomial, monomialMul, cocycle, actmul, mul_assoc] using
    D.μ_mul (D.act_spec g i) (D.act_spec h (D.act g i))

lemma pf (m : ℕ) (f : Fin m → A) : prodFin m f = ∏ i, f i := by
  induction m with
  | zero => simp [prodFin]
  | succ m ih => rw [prodFin, ih, Fin.prod_univ_castSucc]

lemma det (M N : MonomialMat A n) (h : IsMonomialMat M) :
    monomialDet (monomialMul M N) = monomialDet M * monomialDet N := by
  simp only [monomialDet, monomialMul, pf, Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Equiv.prod_comp (Equiv.ofBijective M.perm
    ⟨fun {_ _} => h.1 _ _, h.2⟩) N.diag)

lemma tr (g h : G) : transfer D (g*h) = transfer D g * transfer D h := by
  change monomialDet (inducedMonomial D (g*h)) = _
  rw [rep, det _ _ (mono D g)]
  rfl

lemma build (x : G) (hk : ∀ k, E.K k ↔ D.K (x*k*x⁻¹))
    (hm : ∀ k, E.K k → E.μ k = D.μ (x*k*x⁻¹)) :
    ∃ M : MonomialMat A n, IsMonomialMat M ∧
      ∀ g, monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial E g) M := by
  choose p hp using fun i => D.coset_cover (x * E.T i)
  let b := fun i => x * E.T i * (D.T (p i))⁻¹
  have inj : Function.Injective p := by
    intro i j e
    apply E.coset_unique
    apply (hk _).mpr
    have hi := hp i
    rw [e] at hi
    simpa [mul_assoc] using D.mul_mem hi (D.inv_mem (hp j))
  refine ⟨⟨p, fun i => D.μ (b i)⟩, ⟨fun _ _ => @inj _ _, Finite.surjective_of_injective inj⟩, ?_⟩
  intro g
  have hc (i : Fin n) : E.K (cocycle E i g) := E.act_spec g i
  have he (i : Fin n) : D.K (x * cocycle E i g * x⁻¹) := (hk _).mp (hc i)
  have pe (i : Fin n) : D.act g (p i) = p (E.act g i) := by
    apply unique D (a := x * E.T i * g)
    · simpa [mul_assoc] using D.mul_mem (hp i) (D.act_spec g (p i))
    · simpa [cocycle, mul_assoc] using D.mul_mem (he i) (hp (E.act g i))
  refine extM pe ?_
  intro i
  change D.μ (b i) * D.μ (cocycle D (p i) g) = E.μ (cocycle E i g) * D.μ (b (E.act g i))
  rw [hm _ (hc i), ← D.μ_mul (he i) (hp _)]
  unfold b cocycle
  rw [← D.μ_mul (hp i) (D.act_spec g (p i)), pe]
  simp [mul_assoc]

lemma recover (M : MonomialMat A n) (hb : IsMonomialMat M)
    (h : ∀ g, monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial E g) M) :
    ∃ x : G, (∀ k, E.K k ↔ D.K (x*k*x⁻¹)) ∧
        (∀ k, E.K k → E.μ k = D.μ (x*k*x⁻¹)) := by
  obtain ⟨i, _⟩ := E.coset_cover 1
  let x := D.T (M.perm i) * (E.T i)⁻¹
  have eq (k : G) : D.T (M.perm i) * ((E.T i)⁻¹ * k * E.T i) * (D.T (M.perm i))⁻¹ =
      x*k*x⁻¹ := by simp [x, mul_assoc]
  have ep (g : G) : D.act g (M.perm i) = M.perm (E.act g i) :=
    congrArg (fun N => N.perm i) (h g)
  have f (k : G) : E.K k ↔ E.act ((E.T i)⁻¹ * k * E.T i) i = i := by
    rw [← fixed]
    simp [mul_assoc]
  refine ⟨x, ?_, ?_⟩
  · intro k
    rw [← eq, fixed, ep, f]
    exact ⟨congrArg M.perm, hb.1 _ _⟩
  · intro k hk
    let g := (E.T i)⁻¹ * k * E.T i
    have e : E.act g i = i := (f k).mp hk
    have t : M.diag i * D.μ (cocycle D (M.perm i) g) =
        E.μ (cocycle E i g) * M.diag (E.act g i) :=
      congrArg (fun N => N.diag i) (h g)
    unfold cocycle at t
    rw [ep, e, mul_comm (M.diag i)] at t
    have r := (mul_right_cancel t).symm
    unfold g at r
    rw [eq] at r
    simpa [mul_assoc] using r

lemma core (g : G) : inducedMonomial D g = monomialOne ↔ CoreGL D g := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := D.coset_cover x
    have e : D.act g i = i := congrArg (fun M => M.perm i) h
    have d : D.μ (cocycle D i g) = 1 := congrArg (fun M => M.diag i) h
    unfold cocycle at d
    rw [e] at d
    have k := (fixed D g i).mpr e
    have l := D.inv_mem hi
    have eq : x * g * x⁻¹ = x * (D.T i)⁻¹ * (D.T i * g * (D.T i)⁻¹) *
        (x * (D.T i)⁻¹)⁻¹ := by group
    rw [eq]
    refine ⟨D.mul_mem (D.mul_mem hi k) l, ?_⟩
    rw [D.μ_mul (D.mul_mem hi k) l, D.μ_mul hi k, d, mul_one, ← D.μ_mul hi l,
      mul_inv_cancel, mu1]
  · intro h
    have e (i : Fin n) := (fixed D g i).mp (h (D.T i)).1
    refine extM e ?_
    intro i
    change D.μ (cocycle D i g) = 1
    unfold cocycle
    rw [e]
    exact (h _).2

open Z4 in
def cyclic : TransferData Z4 Z2 2 where
  K x := (match x with | z0 | z2 => true | _ => false) = true
  one_mem := rfl
  mul_mem := by intro a b; cases a <;> cases b <;> decide
  inv_mem := by intro a; cases a <;> decide
  μ x := match x with | z2 => .t | _ => .e
  μ_mul := by intro a b ha hb; cases a <;> cases b <;> first | rfl | contradiction
  T i := if i = 0 then z0 else z1
  act x i := match x with | z0 | z2 => i | _ => 1-i
  act_spec := by intro x i; cases x <;> fin_cases i <;> decide
  coset_unique := by intro i j; fin_cases i <;> fin_cases j <;> decide
  coset_cover := by intro x; cases x <;> decide

open V4 in
def klein : TransferData V4 Z2 2 where
  K x := (match x with | e | a => true | _ => false) = true
  one_mem := rfl
  mul_mem := by intro x y; cases x <;> cases y <;> decide
  inv_mem := by intro x; cases x <;> decide
  μ _ := .e
  μ_mul := by intros; rfl
  T i := if i = 0 then e else b
  act x i := match x with | e | a => i | _ => 1-i
  act_spec := by intro x i; cases x <;> fin_cases i <;> decide
  coset_unique := by intro i j; fin_cases i <;> fin_cases j <;> decide
  coset_cover := by intro x; cases x <;> decide

open V4 in
def klein' : TransferData V4 Z2 2 where
  K x := (match x with | e | b => true | _ => false) = true
  one_mem := rfl
  mul_mem := by intro x y; cases x <;> cases y <;> decide
  inv_mem := by intro x; cases x <;> decide
  μ _ := .e
  μ_mul := by intros; rfl
  T i := if i = 0 then e else a
  act x i := match x with | e | b => i | _ => 1-i
  act_spec := by intro x i; cases x <;> fin_cases i <;> decide
  coset_unique := by intro i j; fin_cases i <;> fin_cases j <;> decide
  coset_cover := by intro x; cases x <;> decide

lemma rows (P : Mat2) (h : mat2Mul P (monomialToMat2 (inducedMonomial klein V4.a)) =
    mat2Mul (monomialToMat2 (inducedMonomial klein' V4.a)) P) :
    ∀ j, P 0 j = P 1 j := by
  intro j
  have t := congrFun (congrFun h 0) j
  fin_cases j <;>
    simpa [mat2Mul, monomialToMat2, inducedMonomial, klein, klein', f2z2Embed,
      f2z2Zero, f2z2Add, f2z2Mul, Fin.reduceFinMk] using t

end OMA.Aux_mo_103984

open OMA.S_mo_103984 OMA.Aux_mo_103984

theorem OMA.solution : type_of% @OMA.S_mo_103984.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro G A _ _ n D
    refine ⟨mono D, rep1 D, rep D, det, fun _ => rfl, tr D, ?_, ?_⟩
    · intro g h
      have t : transfer D 1 = 1 := by
        change monomialDet (inducedMonomial D 1) = _
        simp [rep1, monomialDet, monomialOne, pf]
      rw [tr, tr, tr, mul_right_comm (transfer D g), ← tr, mul_inv_cancel, t, one_mul,
        ← tr, mul_inv_cancel, t]
    · intro E hk hm
      obtain ⟨M, b, h⟩ := build D E 1 (by simpa using fun k => (hk k).symm)
        (by simpa using fun k l => (hm k ((hk k).mpr l)).symm)
      refine ⟨⟨M, b, h⟩, ?_⟩
      intro g
      have e := congrArg monomialDet (h g)
      rw [det _ _ b, det _ _ (mono E g), mul_comm (monomialDet M)] at e
      exact mul_right_cancel e
  · intro G A _ _ n D g
    refine ⟨core D g, fun h => ?_⟩
    change monomialDet (inducedMonomial D g) = _
    simp [(core D g).mpr h, monomialDet, monomialOne, pf]
  · refine ⟨cyclic, Z4.z2, rfl, fun h => ?_⟩
    have e : Z2.t = Z2.e := (h 1).2
    contradiction
  · refine ⟨klein, klein', fun _ => rfl, ?_⟩
    rintro ⟨P, Q, h, _, e⟩
    have t : mat2Mul P Q 0 0 = mat2Mul P Q 1 0 := by
      unfold mat2Mul
      rw [show P 0 = P 1 from funext (rows P (e V4.a))]
    rw [h] at t
    exact (by decide : mat2One 0 0 ≠ mat2One 1 0) t
  · intro G A _ _ n D E
    exact ⟨fun ⟨M, b, h⟩ => recover D E M b h, fun ⟨x, k, m⟩ => build D E x k m⟩
