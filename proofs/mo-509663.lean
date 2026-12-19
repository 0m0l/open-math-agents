import OMAStatements.S_mo_509663
import Mathlib

-- Problem: mo-509663
-- Upstream: https://mathoverflow.net/questions/509663
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_509663
namespace OMA.Aux_mo_509663

lemma reconstruct :
    ∀ (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
        (mul : A → A → A) (u : A) (Δ : A → List (A × A)) (ε : A → R),
        IsFrobeniusAlg R mul u Δ ε →
        (∀ a, a = (Δ u).foldr (fun p acc => ε (mul a p.1) • p.2 + acc) 0) ∧
        (∀ b, b = (Δ u).foldr (fun p acc => ε (mul p.2 b) • p.1 + acc) 0) ∧
        (∀ a, (∀ b, ε (mul a b) = 0) → a = 0) ∧
        (∀ b, (∀ a, ε (mul a b) = 0) → b = 0) ∧
        (∃ gens : List A, ∀ a : A, ∃ coeffs : List R, a = linComb coeffs gens) := by
  intro R A _ _ _ m u D e h
  obtain ⟨_, l, r, ea, es, cl, cr, dl, dr⟩ := h
  have L (a : A) : a = (D u).foldr (fun p acc => e (m a p.1) • p.2 + acc) 0 := by
    have t := dl a u A (fun x y => e x • y)
      ⟨by intros; dsimp only; rw [ea, add_smul], by intros; dsimp only; rw [es, mul_smul],
       by intros; dsimp only; rw [smul_add], by intros; dsimp only; rw [← mul_smul, mul_comm, mul_smul]⟩
    rw [r] at t
    exact (cl a).symm.trans (t.trans (by simp [evalTensor, mapLeft, List.foldr_map]))
  have H (b : A) : b = (D u).foldr (fun p acc => e (m p.2 b) • p.1 + acc) 0 := by
    have t := dr u b A (fun x y => e y • x)
      ⟨by intros; dsimp only; rw [smul_add], by intros; dsimp only; rw [← mul_smul, mul_comm, mul_smul],
       by intros; dsimp only; rw [ea, add_smul], by intros; dsimp only; rw [es, mul_smul]⟩
    rw [l] at t
    exact (cr b).symm.trans (t.trans (by simp [evalTensor, mapRight, List.foldr_map]))
  refine ⟨L, H, ?_, ?_, (D u).map Prod.snd, ?_⟩
  · intro a ha
    apply (L a).trans
    induction D u with
    | nil => rfl
    | cons p ps ih => simp only [List.foldr_cons, ha, zero_smul, zero_add] at ih ⊢; exact ih
  · intro b hb
    apply (H b).trans
    induction D u with
    | nil => rfl
    | cons p ps ih => simp only [List.foldr_cons, hb, zero_smul, zero_add] at ih ⊢; exact ih
  · intro a
    refine ⟨(D u).map (fun p => e (m a p.1)), (L a).trans ?_⟩
    induction D u with
    | nil => rfl
    | cons p ps ih => simp [linComb, ih]

abbrev integers : CommRing Int where
  add := Int.add
  zero := 0
  neg := Int.neg
  mul := Int.mul
  npow := npowRec
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

abbrev sequences : AddCommGroup FinSuppZ := by
  let : Zero FinSuppZ := ⟨ ⟨fun _ => 0, 0, fun _ _ => rfl⟩⟩
  let : Add FinSuppZ := ⟨fun f g => ⟨fun n => f.val n + g.val n, by
    obtain ⟨i, hi⟩ := f.property
    obtain ⟨j, hj⟩ := g.property
    exact ⟨max i j, fun n hn => by dsimp only; rw [hi n (by omega), hj n (by omega)]; rfl⟩⟩⟩
  let : Neg FinSuppZ := ⟨fun f => ⟨fun n => -f.val n, by
    obtain ⟨i, hi⟩ := f.property
    exact ⟨i, fun n hn => by dsimp only; rw [hi n hn]; rfl⟩⟩⟩
  exact {
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := Subtype.ext (funext fun _ => Int.add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (funext fun _ => Int.add_comm _ _)
  zero_add _ := Subtype.ext (funext fun _ => Int.zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => Int.add_zero _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => Int.add_left_neg _) }

lemma descent
     : ∀ (C : Type) [AddCommGroup C] (d σ : C → C) (mul : C → C → C),
      (∀ x y, d (x + y) = d x + d y) →
      (∀ x, d (d x) = 0) →
      (∀ x y, σ (x + y) = σ x + σ y) →
      (∀ x, σ (σ x) = x) →
      (∀ x, d (σ x) = -σ (d x)) →
      (∀ x1 x2 y, mul (x1 + x2) y = mul x1 y + mul x2 y) →
      (∀ x y1 y2, mul x (y1 + y2) = mul x y1 + mul x y2) →
      (∀ x y, d (mul x y) = mul (d x) y + mul (σ x) (d y)) →
      ∃ (hMul : Homol d → Homol d → Homol d) (hZero : Homol d),
        (∀ u : C, ∃ z : Cycle d, z.1 = d u ∧ homolClass z = hZero) ∧
        (∀ α, hMul hZero α = hZero) ∧
        (∀ (x y : Cycle d) (hxy : d (mul x.1 y.1) = 0),
          hMul (homolClass x) (homolClass y) = homolClass ⟨mul x.1 y.1, hxy⟩) ∧
        ((∀ x y z, mul (mul x y) z = mul x (mul y z)) →
          ∀ α β γ, hMul (hMul α β) γ = hMul α (hMul β γ)) := by
  intro C _ d s m hd dd hs ss ds ml mr dm
  have az {f : C → C} (h : ∀ x y, f (x+y) = f x + f y) : f 0 = 0 := by
    apply add_left_cancel (a := f 0)
    rw [← h, zero_add, add_zero]
  have zl (y : C) : m 0 y = 0 := az (f := fun x => m x y) (fun x z => ml x z y)
  have zr (x : C) : m x 0 = 0 := az (mr x)
  let p (x y : Cycle d) : Cycle d :=
    ⟨m x.val y.val, by rw [dm, x.property, y.property, zl, zr, add_zero]⟩
  let f (x y : Cycle d) := homolClass (p x y)
  have hr (x y z : Cycle d) (h : HomolRel d y z) : f x y = f x z := by
    obtain ⟨u, hu⟩ := h
    apply Quot.sound
    refine ⟨m (s x.val) u, ?_⟩
    change m x.val y.val - m x.val z.val = _
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add.mp hu, mr, dm, ds, x.property,
      az hs, neg_zero, zl, zero_add, ss]
  have hl (x y z : Cycle d) (h : HomolRel d x y) : f x z = f y z := by
    obtain ⟨u, hu⟩ := h
    apply Quot.sound
    refine ⟨m u z.val, ?_⟩
    change m x.val z.val - m y.val z.val = _
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add.mp hu, ml, dm, z.property, zr, add_zero]
  let o : Cycle d := ⟨0, az hd⟩
  refine ⟨Quot.lift₂ f hr hl, homolClass o, ?_, ?_, fun _ _ _ => rfl, ?_⟩
  · intro u
    exact ⟨⟨d u, dd u⟩, rfl, Quot.sound ⟨u, sub_zero _⟩⟩
  · intro a
    refine Quot.inductionOn a fun x => ?_
    exact congrArg homolClass (show p o x = o from Subtype.ext (zl x.val))
  · intro ha a b c
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
    exact congrArg homolClass (show p (p x y) z = p x (p y z) from
      Subtype.ext (ha x.val y.val z.val))

end OMA.Aux_mo_509663
open OMA.Aux_mo_509663

theorem OMA.solution : type_of% @OMA.S_mo_509663.main := by
  refine ⟨⟨reconstruct, ?_⟩, descent, ?_, ?_, ?_⟩
  ·
    let := integers
    let : Semiring Int := integers.toCommSemiring.toSemiring
    let := sequences
    let mods : Module Int FinSuppZ := {
      smul := fun r f => ⟨fun n => r * f.val n, by
        obtain ⟨i, hi⟩ := f.property
        exact ⟨i, fun n hn => by dsimp only; rw [hi n hn, Int.mul_zero]⟩⟩
      one_smul := fun _ => Subtype.ext (funext fun _ => Int.one_mul _)
      mul_smul := fun _ _ _ => Subtype.ext (funext fun _ => Int.mul_assoc _ _ _)
      zero_smul := fun _ => Subtype.ext (funext fun _ => Int.zero_mul _)
      smul_zero := fun _ => Subtype.ext (funext fun _ => Int.mul_zero _)
      add_smul := fun _ _ _ => Subtype.ext (funext fun _ => Int.add_mul _ _ _)
      smul_add := fun _ _ _ => Subtype.ext (funext fun _ => Int.mul_add _ _ _) }
    refine ⟨integers, sequences, mods, ?_⟩
    intro m u D e h
    obtain ⟨gs, hg⟩ := (reconstruct Int FinSuppZ m u D e h).2.2.2.2
    have bound (ls : List FinSuppZ) :
        ∃ N : Nat, ∀ n ≥ N, ∀ rs : List Int, (linComb rs ls).val n = 0 := by
      induction ls with
      | nil => exact ⟨0, fun n _ rs => by cases rs <;> rfl⟩
      | cons g ls ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, hj⟩ := g.property
        refine ⟨max i j, ?_⟩
        intro n hn rs
        cases rs with
        | nil => rfl
        | cons r rs =>
          change r * g.val n + (linComb rs ls).val n = 0
          rw [hi n (by omega), hj n (by omega), Int.mul_zero, Int.add_zero]
    obtain ⟨N, hn⟩ := bound gs
    let x : FinSuppZ := ⟨fun n => if n = N then 1 else 0,
      N+1, fun n hle => if_neg (by omega)⟩
    obtain ⟨rs, hr⟩ := hg x
    have hh := hn N (Nat.le_refl _) rs
    rw [← hr] at hh
    change (if N = N then (1 : Int) else 0) = 0 at hh
    rw [if_pos rfl] at hh
    exact absurd hh (by decide)
  
  · intro R _
    let ag : AddCommGroup (R × R) := by
      let : Zero (R × R) := ⟨(0,0)⟩
      let : Add (R × R) := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
      let : Neg (R × R) := ⟨fun x => (-x.1, -x.2)⟩
      exact {
        sub := fun a b => a + -b
        nsmul := nsmulRec
        zsmul := zsmulRec
        add_assoc := fun _ _ _ => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
        add_comm := fun _ _ => Prod.ext (add_comm _ _) (add_comm _ _)
        zero_add := fun _ => Prod.ext (zero_add _) (zero_add _)
        add_zero := fun _ => Prod.ext (add_zero _) (add_zero _)
        neg_add_cancel := fun _ => Prod.ext (neg_add_cancel _) (neg_add_cancel _) }
    let : AddCommMonoid (R × R) := ag.toAddCommMonoid
    let modR : Module R (R × R) := {
      smul := fun r x => (r * x.1, r * x.2)
      one_smul := fun _ => Prod.ext (one_mul _) (one_mul _)
      mul_smul := fun _ _ _ => Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
      zero_smul := fun _ => Prod.ext (zero_mul _) (zero_mul _)
      smul_zero := fun _ => Prod.ext (mul_zero _) (mul_zero _)
      add_smul := fun _ _ _ => Prod.ext (add_mul _ _ _) (add_mul _ _ _)
      smul_add := fun _ _ _ => Prod.ext (mul_add _ _ _) (mul_add _ _ _) }
    have pa (x y : R × R) : x + y = (x.1+y.1, x.2+y.2) := rfl
    have ps (r : R) (x : R × R) : r • x = (r*x.1, r*x.2) := rfl
    have pz : (0 : R × R) = (0,0) := rfl
    refine ⟨ag, modR, ?_, ?_, ?_, ?_⟩
    · intros
      simp only [sphereMul, add_mul, mul_add, mul_assoc, add_assoc]
    · refine ⟨?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
          simp only [sphereMul, pa, ps, mul_add, mul_comm,
            mul_left_comm, add_assoc, add_left_comm]
      · intro a
        simp only [sphereMul, zero_mul, one_mul, zero_add]
      · intro a
        simp only [sphereMul, mul_zero, mul_one, add_zero]
      · intro a
        simp only [applyCounitLeft, sphereDelta, sphereCounit, List.foldr_cons,
          List.foldr_nil, pa, ps, pz, mul_zero, mul_one, one_mul, add_zero, zero_add]
      · intro a
        simp only [applyCounitRight, sphereDelta, sphereCounit, List.foldr_cons,
          List.foldr_nil, pa, ps, pz, zero_mul, one_mul, add_zero, zero_add]
      all_goals
        intro a b M _ _ B h
        obtain ⟨al, sl, ar, sr⟩ := h
        let F (x y : R × R) : M := x.1 • (y.1 • B (1,0) (1,0) + y.2 • B (1,0) (0,1)) +
              x.2 • (y.1 • B (0,1) (1,0) + y.2 • B (0,1) (0,1))
        have expand (x y : R × R) : B x y = F x y := by
          unfold F
          have de (z : R × R) : z.1 • ((1,0) : R × R) + z.2 • ((0,1) : R × R) = z := by
            simp only [pa, ps, mul_one, mul_zero, add_zero, zero_add]
          conv => lhs; rw [← de x, ← de y, al, sl, sl, ar, ar, sr, sr, sr, sr]
        simp only [evalTensor, sphereDelta, mapLeft, mapRight, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil, sphereMul, mul_zero, zero_mul, one_mul, mul_one,
          add_zero, zero_add]
        simp only [expand]
        simp only [F, mul_zero, mul_one, zero_smul, one_smul, zero_add, add_smul, ← mul_smul,
          mul_comm, add_comm, add_left_comm, add_assoc]
    · intro M _ _ T h a
      obtain ⟨_, sl, _, sm, _, sr⟩ := h
      have l (y z) : T (0,0) y z = 0 := by
        simpa only [ps, zero_mul, zero_smul] using sl 0 (0,0) y z
      have m (x z) : T x (0,0) z = 0 := by
        simpa only [ps, zero_mul, zero_smul] using sm 0 x (0,0) z
      have r (x y) : T x y (0,0) = 0 := by
        simpa only [ps, zero_mul, zero_smul] using sr 0 x y (0,0)
      simp only [evalCoassocLeft, evalCoassocRight, sphereDelta, List.foldr_cons,
        List.foldr_nil, l, m, r, zero_add, add_zero, add_assoc]
    · intro n
      by_cases hn : n % 2 = 0 <;> simp only [hn] <;> simp only [evalTensor, sphereDelta, List.foldr_cons, List.foldr_nil,
        pa, pz, mul_one, one_mul, mul_zero, add_zero, zero_add, neg_add_cancel, if_true, if_false]
  · intro n A inst hn hz hx m ha u hu
    obtain ⟨x, hx⟩ := hx
    have he : u + u = u := by rw [hz n (by omega) u, zero_add]
    have t := ha n 0 u u x
    rw [he, hu] at t
    have cancel {G : Type} [AddCommGroup G] {y : G} (hy : y = y + y) : y = 0 :=
      add_left_cancel (hy.symm.trans (add_zero y).symm)
    have transport (k : Int) (e : (0 : Int) = k) :
        cast (congrArg A e) x = 0 → x = 0 := by cases e; exact fun h => h
    exact hx (transport (n + 0 - n) (by omega) (cancel t))
  · intro n A _ hz op k hk x
    exact hz _ (by omega) _
