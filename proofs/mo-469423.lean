import OMAStatements.S_mo_469423
import Mathlib

-- Problem: mo-469423
-- Upstream: https://mathoverflow.net/questions/469423
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_469423
namespace OMA.Aux_mo_469423

lemma parity {n : ℕ} (v : Fin (n+1) → Bool) :
    xorBits v = false ↔ xorBits (fun i : Fin n => v i.castSucc) = v (Fin.last n) := by
  have aux (k : ℕ) (h : k ≤ n) :
      xorBitsAux k (n+1) (by omega) v =
      xorBitsAux k n h (fun i => v i.castSucc) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [xorBitsAux, xorBitsAux, ih (by omega)]
      rfl
  unfold xorBits
  rw [xorBitsAux, aux n le_rfl]
  exact (show ∀ a b : Bool, xor a b = false ↔ a = b by decide) _ _

noncomputable def bits (r : ℕ) : EvenBits r ≃ Fin (realPlaceBound r) := by
  classical
  cases r with
  | zero =>
    exact { toFun := fun _ => ⟨0, by decide⟩
            invFun := fun _ => ⟨fun _ => false, rfl⟩
            left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
            right_inv := fun i => by apply Fin.ext; have := i.isLt; simp [realPlaceBound] at *; omega }
  | succ n =>
    let p : EvenBits (n+1) → Fin n → Bool := fun x i => x.val i.castSucc
    have bij : Function.Bijective p := by
      constructor
      · intro x y he
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun he j) i
        exact ((parity x.val).mp x.property).symm.trans
          ((congrArg xorBits he).trans ((parity y.val).mp y.property))
      · intro v
        let w := Fin.snoc (α := fun _ => Bool) v (xorBits v)
        have hw : (fun i : Fin n => w i.castSucc) = v := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
        refine ⟨⟨w, (parity w).mpr ?_⟩, hw⟩
        rw [hw]
        exact (Fin.snoc_last (α := fun _ => Bool) _ _).symm
    exact (Equiv.ofBijective p bij).trans
      (Fintype.equivFinOfCardEq (by simp [realPlaceBound]))

lemma product {n : ℕ} (f : Fin n → ℕ) :
    prodFin f = ∏ i, f i := by
  have aux (k : ℕ) (h : k ≤ n) :
      prodFinAux k n h f = ∏ i : Fin k, f (i.castLE h) := by
    induction k with
    | zero => simp [prodFinAux]
    | succ k ih =>
      rw [prodFinAux, Fin.prod_univ_castSucc, ih (by omega)]
      rfl
  exact aux n le_rfl

lemma family {n : ℕ} {T : Fin n → Type} {b : Fin n → ℕ}
    (h : ∀ i, IsFiniteBound (T i) (b i)) :
    IsFiniteBound (∀ i, T i) (prodFin b) := by
  classical
  unfold IsFiniteBound at h
  choose e he using h
  let E : (∀ i, Fin (b i)) ≃ Fin (prodFin b) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, product])
  exact ⟨fun x => E (fun i => e i (x i)), fun _ _ H =>
    funext fun i => he i _ _ (congrFun (E.injective H) i)⟩

lemma component (D : ABHNIntegralData) :
    IsFiniteBound D.BrO.G (realPlaceBound D.r1) := by
  refine ⟨fun x => bits D.r1 ⟨D.realInv (D.incl.toFun x), D.abhn_sum_zero x⟩, ?_⟩
  intro x y h
  exact D.incl_inj x y (D.abhn_unramified_inj x y
    (congrArg Subtype.val ((bits D.r1).injective h)))

lemma cancel (A : AbGroup) (a x y : A.G) (h : A.add a x = A.add a y) : x = y := by
  have e := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at e

lemma liftExact {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (h : IsExact f g) : ∃ t : B.G → A.G, ∀ x y, t x = t y → g.toFun x = g.toFun y → x = y := by
  classical
  let : Nonempty B.G := ⟨B.zero⟩
  let r := Function.invFun g.toFun
  have hz : g.toFun B.zero = C.zero := by
    apply cancel C (g.toFun B.zero)
    rw [← g.map_add, B.zero_add, C.add_comm _ C.zero, C.zero_add]
  have pre (x : B.G) : ∃ a, f.toFun a = B.add (B.neg (r (g.toFun x))) x := by
    apply h.2
    have hr : g.toFun (r (g.toFun x)) = g.toFun x := Function.invFun_eq ⟨x, rfl⟩
    rw [g.map_add]
    conv_lhs => rhs; rw [← hr]
    rw [← g.map_add, B.add_left_neg, hz]
  choose t ht using pre
  refine ⟨t, fun x y he hg => ?_⟩
  have e := (ht x).symm.trans ((congrArg f.toFun he).trans (ht y))
  rw [hg] at e
  exact cancel B _ _ _ e

end OMA.Aux_mo_469423

open OMA.Aux_mo_469423

theorem OMA.solution : type_of% @OMA.S_mo_469423.main := by
  refine ⟨fun r => ⟨bits r, (bits r).symm, (bits r).left_inv, (bits r).right_inv⟩,
    component, ?_, ?_, ?_⟩
  · intro D h x
    obtain ⟨e, he⟩ := component D
    apply he
    have one : realPlaceBound D.r1 = 1 := by simp [realPlaceBound, h]
    apply Fin.ext
    have h₁ := (e x).isLt
    have h₂ := (e D.BrO.zero).isLt
    omega
  · intro D h
    simpa [realPlaceBound, h] using component D
  · intro S φ
    obtain ⟨a, ha⟩ := family S.stalkFin
    obtain ⟨b, hb⟩ := family (fun j => component (S.comp j))
    obtain ⟨t, ht⟩ := liftExact S.norm_exact
    let enc := fun x : S.BrXred.G =>
      (a (S.h1Decomp (t x)), b (S.normDecomp (S.pullback.toFun x)))
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => enc (S.redMap.toFun (φ i))) (by simp)
    refine ⟨i, j, hij, S.red_inj _ _ (ht _ _ ?_ ?_)⟩
    · exact S.h1Decomp_inj _ _ (ha _ _ (congrArg Prod.fst he))
    · exact S.normDecomp_inj _ _ (hb _ _ (congrArg Prod.snd he))
