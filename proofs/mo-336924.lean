import OMAStatements.S_mo_336924
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_336924

namespace PfX

open Classical

theorem mcongr (X : MeasSpace) {S T : X.Elem → Prop} (h : X.Meas S) (e : ∀ x, S x ↔ T x) :
    X.Meas T := by
  have : S = T := funext fun x => propext (e x)
  exact this ▸ h

theorem muniv (X : MeasSpace) : X.Meas (fun _ => True) :=
  mcongr X (X.meas_compl X.meas_empty) (fun _ => by simp)

theorem munion (X : MeasSpace) {S T : X.Elem → Prop} (hS : X.Meas S) (hT : X.Meas T) :
    X.Meas (fun x => S x ∨ T x) := by
  let f : ℕ → X.Elem → Prop := fun n => match n with | 0 => S | _ + 1 => T
  have hf : ∀ n, X.Meas (f n) := by
    intro n; cases n with
    | zero => exact hS
    | succ n => exact hT
  refine mcongr X (X.meas_iUnion hf) (fun x => ?_)
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr hn
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem minter (X : MeasSpace) {S T : X.Elem → Prop} (hS : X.Meas S) (hT : X.Meas T) :
    X.Meas (fun x => S x ∧ T x) :=
  mcongr X (X.meas_compl (munion X (X.meas_compl hS) (X.meas_compl hT)))
    (fun x => by tauto)

theorem mIUnion (X : MeasSpace) {ι : Type} [Countable ι] (f : ι → X.Elem → Prop)
    (hf : ∀ i, X.Meas (f i)) : X.Meas (fun x => ∃ i, f i x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact mcongr X X.meas_empty (fun x => by simp)
  · obtain ⟨s, hs⟩ := exists_surjective_nat ι
    refine mcongr X (X.meas_iUnion (f := fun n => f (s n)) (fun n => hf _)) (fun x => ?_)
    constructor
    · rintro ⟨n, hn⟩; exact ⟨_, hn⟩
    · rintro ⟨i, hi⟩
      obtain ⟨n, rfl⟩ := hs i
      exact ⟨n, hi⟩

theorem mIInter (X : MeasSpace) {ι : Type} [Countable ι] (f : ι → X.Elem → Prop)
    (hf : ∀ i, X.Meas (f i)) : X.Meas (fun x => ∀ i, f i x) :=
  mcongr X (X.meas_compl (mIUnion X (fun i x => ¬ f i x) (fun i => X.meas_compl (hf i))))
    (fun x => by simp)

theorem spre {α : Type} {G : (α → Prop) → Prop} (X : MeasSpace) (h : X.Elem → α)
    (hG : ∀ S, G S → X.Meas (fun x => S (h x))) {S : α → Prop} (hS : SigmaGen G S) :
    X.Meas (fun x => S (h x)) := by
  induction hS with
  | base hs => exact hG _ hs
  | empty => exact X.meas_empty
  | compl _ ih => exact X.meas_compl ih
  | iUnion _ ih => exact X.meas_iUnion ih

theorem mrect {X Y : MeasSpace} {U : X.Elem → Prop} {V : Y.Elem → Prop} (hU : X.Meas U)
    (hV : Y.Meas V) : (prodSpace X Y).Meas (fun p => U p.1 ∧ V p.2) :=
  SigmaGen.base ⟨U, V, hU, hV, rfl⟩

theorem mprodpre {X Y : MeasSpace} (Z : MeasSpace) (h : Z.Elem → X.Elem × Y.Elem)
    (hh : ∀ U V, X.Meas U → Y.Meas V → Z.Meas (fun z => U (h z).1 ∧ V (h z).2))
    {S : X.Elem × Y.Elem → Prop} (hS : (prodSpace X Y).Meas S) : Z.Meas (fun z => S (h z)) := by
  have hS' : SigmaGen (ProdRect X Y) S := hS
  refine spre Z h ?_ hS'
  rintro R ⟨U, V, hU, hV, rfl⟩
  exact hh U V hU hV

theorem sec1 {Z X : MeasSpace} {S : Z.Elem × X.Elem → Prop} (hS : (prodSpace Z X).Meas S)
    (z : Z.Elem) : X.Meas (fun x => S (z, x)) := by
  refine mprodpre X (fun x => (z, x)) (fun U V hU hV => ?_) hS
  by_cases hz : U z
  · exact mcongr X hV (fun x => by simp [hz])
  · exact mcongr X X.meas_empty (fun x => by simp [hz])

theorem sec2 {Z X : MeasSpace} {S : Z.Elem × X.Elem → Prop} (hS : (prodSpace Z X).Meas S)
    (x : X.Elem) : Z.Meas (fun z => S (z, x)) := by
  refine mprodpre Z (fun z => (z, x)) (fun U V hU hV => ?_) hS
  by_cases hx : V x
  · exact mcongr Z hU (fun z => by simp [hx])
  · exact mcongr Z Z.meas_empty (fun z => by simp [hx])

theorem cantor_pre (X : MeasSpace) (h : X.Elem → ℕ → Bool)
    (hh : ∀ n, X.Meas (fun x => h x n = true)) {S : (ℕ → Bool) → Prop}
    (hS : cantorSpace.Meas S) : X.Meas (fun x => S (h x)) := by
  have hS' : SigmaGen CantorCyl S := hS
  refine spre X h ?_ hS'
  rintro R ⟨n, rfl⟩
  exact hh n

theorem bool_pre (X : MeasSpace) (h : X.Elem → Bool) (hh : X.Meas (fun x => h x = true))
    (S : Bool → Prop) : X.Meas (fun x => S (h x)) := by
  by_cases h1 : S true <;> by_cases h0 : S false
  · exact mcongr X (muniv X) (fun x => by cases h x <;> simp [h1, h0])
  · exact mcongr X hh (fun x => by cases h x <;> simp [h1, h0])
  · exact mcongr X (X.meas_compl hh) (fun x => by cases h x <;> simp [h1, h0])
  · exact mcongr X X.meas_empty (fun x => by cases h x <;> simp [h1, h0])

theorem nat_prod {Z : MeasSpace} {α : Type} (h : Z.Elem × ℕ → α) (S : α → Prop)
    (hh : ∀ n, Z.Meas (fun z => S (h (z, n)))) :
    (prodSpace Z natSpace).Meas (fun p => S (h p)) := by
  refine mcongr _ (mIUnion (prodSpace Z natSpace)
    (fun n (p : Z.Elem × ℕ) => S (h (p.1, n)) ∧ p.2 = n)
    (fun n => mrect (X := Z) (Y := natSpace) (hh n) (V := fun m : ℕ => m = n) trivial)) (fun p => ?_)
  constructor
  · rintro ⟨n, h1, h2⟩
    rcases p with ⟨z, m⟩
    simp only at h2
    subst h2
    exact h1
  · intro hp
    exact ⟨p.2, hp, rfl⟩

theorem homext {X Y : MeasSpace} (f g : MeasHom X Y) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  have : f = g := funext h
  subst this
  rfl

/-- countable determination -/
theorem rep {E X : MeasSpace} {S : E.Elem × X.Elem → Prop} (hS : (prodSpace E X).Meas S) :
    ∃ (A : ℕ → E.Elem → Prop) (B : ℕ → X.Elem → Prop) (W : (ℕ → Bool) × (ℕ → Bool) → Prop),
      (∀ n, E.Meas (A n)) ∧ (∀ n, X.Meas (B n)) ∧
      (prodSpace cantorSpace cantorSpace).Meas W ∧
      ∀ e x, S (e, x) ↔ W (fun n => decide (A n e), fun n => decide (B n x)) := by
  have hS' : SigmaGen (ProdRect E X) S := hS
  clear hS
  induction hS' with
  | base hs =>
    rcases hs with ⟨U, V, hU, hV, rfl⟩
    refine ⟨fun _ => U, fun _ => V, fun q => q.1 0 = true ∧ q.2 0 = true, fun _ => hU,
      fun _ => hV, mrect (X := cantorSpace) (Y := cantorSpace) (U := fun a => a 0 = true)
        (V := fun a => a 0 = true) (SigmaGen.base ⟨0, rfl⟩) (SigmaGen.base ⟨0, rfl⟩), ?_⟩
    intro e x; simp
  | empty =>
    refine ⟨fun _ _ => True, fun _ _ => True, fun _ => False, fun _ => muniv E,
      fun _ => muniv X, (prodSpace cantorSpace cantorSpace).meas_empty, ?_⟩
    intro e x; simp
  | compl _ ih =>
    obtain ⟨A, B, W, hA, hB, hW, hr⟩ := ih
    refine ⟨A, B, fun q => ¬ W q, hA, hB, (prodSpace cantorSpace cantorSpace).meas_compl hW, ?_⟩
    intro e x; simp only [hr]
  | @iUnion f _ ih =>
    choose A B W hA hB hW hr using ih
    refine ⟨fun n => A (Nat.unpair n).1 (Nat.unpair n).2,
      fun n => B (Nat.unpair n).1 (Nat.unpair n).2,
      fun q => ∃ k, W k (fun m => q.1 (Nat.pair k m), fun m => q.2 (Nat.pair k m)),
      fun n => hA _ _, fun n => hB _ _, ?_, ?_⟩
    · refine mIUnion _ _ (fun k => ?_)
      refine mprodpre (prodSpace cantorSpace cantorSpace) _ (fun U V hU hV => ?_) (hW k)
      refine mrect (X := cantorSpace) (Y := cantorSpace) (U := fun a : ℕ → Bool => U (fun m => a (Nat.pair k m)))
        (V := fun a : ℕ → Bool => V (fun m => a (Nat.pair k m))) ?_ ?_
      · exact cantor_pre cantorSpace _ (fun n => SigmaGen.base ⟨_, rfl⟩) hU
      · exact cantor_pre cantorSpace _ (fun n => SigmaGen.base ⟨_, rfl⟩) hV
    · intro e x
      simp only [Nat.unpair_pair]
      exact exists_congr (fun k => hr k e x)

theorem no_exp (X Y : MeasSpace) (γ : X.Elem → ℕ → Bool)
    (hγ : ∀ n, X.Meas (fun x => γ x n = true)) (hs : Function.Surjective γ)
    (S0 : Y.Elem → Prop) (hS0 : Y.Meas S0) (y1 y0 : Y.Elem) (h1 : S0 y1) (h0 : ¬ S0 y0) :
    ¬ HasExpInMeas X Y := by
  rintro ⟨E, ev, hev⟩
  have hT : (prodSpace E X).Meas (fun p => S0 (ev.toFun p)) := ev.measurable hS0
  obtain ⟨A, B, W, hA, hB, hW, hr⟩ := rep hT
  let β : X.Elem → ℕ → Bool := fun x n => decide (B n x)
  have hβ : ∀ n, X.Meas (fun x => β x n = true) :=
    fun n => mcongr X (hB n) (fun x => by simp [β])
  let D : X.Elem → Prop := fun x => ¬ W (γ x, β x)
  have hD : X.Meas D := by
    refine X.meas_compl ?_
    refine mprodpre X (fun x => (γ x, β x)) (fun U V hU hV => ?_) hW
    exact minter X (cantor_pre X γ hγ hU) (cantor_pre X β hβ hV)
  let F : MeasHom (prodSpace unitSpace X) Y :=
    ⟨fun p => if D p.2 then y1 else y0, by
      intro S hS
      have hD' : X.Meas (fun x => S (if D x then y1 else y0)) := by
        by_cases k1 : S y1 <;> by_cases k0 : S y0
        · exact mcongr X (muniv X) (fun x => by by_cases hx : D x <;> simp [hx, k1, k0])
        · exact mcongr X hD (fun x => by by_cases hx : D x <;> simp [hx, k1, k0])
        · exact mcongr X (X.meas_compl hD) (fun x => by by_cases hx : D x <;> simp [hx, k1, k0])
        · exact mcongr X X.meas_empty (fun x => by by_cases hx : D x <;> simp [hx, k1, k0])
      exact mcongr _ (mrect (muniv unitSpace) hD') (fun p => by simp)⟩
  obtain ⟨g, hg, -⟩ := hev unitSpace F
  obtain ⟨x, hx⟩ := hs (fun n => decide (A n (g.toFun ())))
  have k := hr (g.toFun ()) x
  rw [hg () x, ← hx] at k
  change S0 (if D x then y1 else y0) ↔ W (γ x, β x) at k
  by_cases hDx : D x
  · simp only [hDx, if_true] at k
    exact hDx (k.1 h1)
  · simp only [hDx, if_false] at k
    exact hDx (fun hw => h0 (k.2 hw))

end PfX

end OMA.S_mo_336924

namespace OMA.S_mo_336924

namespace PfX

open Classical

theorem c1x : ¬ HasExpInMeas cantorSpace boolSpace :=
  no_exp cantorSpace boolSpace id (fun n => SigmaGen.base ⟨n, rfl⟩) Function.surjective_id
    (fun b => b = true) trivial true false rfl (by simp)

theorem c2a : IsExpInMeas natSpace boolSpace cantorSpace := by
  refine ⟨⟨fun p => p.1 p.2, fun {S} _ => ?_⟩, fun Z f => ?_⟩
  · exact nat_prod (Z := cantorSpace) (fun p => p.1 p.2) S
      (fun n => bool_pre cantorSpace (fun a => a n) (SigmaGen.base ⟨n, rfl⟩) S)
  · refine ⟨⟨fun z n => f.toFun (z, n), fun {S} hS => cantor_pre Z _
      (fun n => sec2 (f.measurable (S := fun b => b = true) trivial) n) hS⟩, fun z x => rfl,
      fun g' hg' => homext _ _ (fun z => funext fun n => hg' z n)⟩

theorem c2b : ∀ P : MeasSpace → Prop, IsProdPreservingCCC P → ¬ P natSpace := by
  rintro P ⟨-, -, hexp⟩ hN
  obtain ⟨E1, hP1, ev1, hu1⟩ := hexp _ _ hN hN
  obtain ⟨E2, -, hE2⟩ := hexp E1 natSpace hP1 hN
  refine no_exp E1 natSpace (fun e n => decide (ev1.toFun (e, n) = (1 : ℕ))) ?_ ?_ (fun m : ℕ => m = 0)
    trivial (0 : ℕ) (1 : ℕ) rfl (by simp) ⟨E2, hE2⟩
  · intro n
    exact mcongr E1 (sec2 (ev1.measurable (S := fun m : ℕ => m = 1) trivial) n) (fun e => by simp; rfl)
  · intro a
    let F : MeasHom (prodSpace unitSpace natSpace) natSpace :=
      ⟨fun p => if a p.2 then (1 : ℕ) else (0 : ℕ), fun {S} _ =>
        nat_prod (Z := unitSpace) (fun p => if a p.2 then (1 : ℕ) else (0 : ℕ)) S (fun n => trivial)⟩
    obtain ⟨g, hg, -⟩ := hu1 unitSpace F
    refine ⟨g.toFun (), funext fun n => ?_⟩
    show decide (ev1.toFun (g.toFun (), n) = (1 : ℕ)) = a n
    rw [hg () n]
    cases h : a n <;> simp [F, h] <;> rfl

def expF (X Y : MeasSpace) : MeasSpace where
  Elem := MeasHom X Y
  Meas := SigmaGen (fun S => ∃ x U, Y.Meas U ∧ S = fun e : MeasHom X Y => U (e.toFun x))
  meas_empty := SigmaGen.empty
  meas_compl h := SigmaGen.compl h
  meas_iUnion hf := SigmaGen.iUnion hf

theorem fin_of (X : MeasSpace) [Finite X.Elem] : IsFiniteSpace X := Finite.exists_equiv_fin X.Elem

theorem finite_of {X : MeasSpace} (h : IsFiniteSpace X) : Finite X.Elem := by
  obtain ⟨n, ⟨e⟩⟩ := h
  exact Finite.of_equiv _ e.symm

theorem c3exp (X Y : MeasSpace) (hX : IsFiniteSpace X) (hY : IsFiniteSpace Y) :
    ∃ E, IsFiniteSpace E ∧ IsExpInMeas X Y E := by
  have := finite_of hX
  have := finite_of hY
  refine ⟨expF X Y, ?_, ?_⟩
  · haveI : Finite (MeasHom X Y) := Finite.of_injective (fun e : MeasHom X Y => e.toFun)
      (fun a b h => homext a b (fun x => congrFun h x))
    have : Finite (expF X Y).Elem := this
    exact fin_of (expF X Y)
  · obtain ⟨s, hs⟩ := exists_surjective_nat (X.Elem → Prop)
    refine ⟨⟨fun p => p.1.toFun p.2, fun {S} hS => ?_⟩, fun Z f => ?_⟩
    · refine mcongr _ (mIUnion (prodSpace (expF X Y) X)
        (fun n (p : MeasHom X Y × X.Elem) =>
          (X.Meas (s n) ∧ ∀ x, S (p.1.toFun x) ↔ s n x) ∧ s n p.2) (fun n => ?_)) (fun p => ?_)
      · by_cases hn : X.Meas (s n)
        · refine mcongr _ (mrect (X := expF X Y) (Y := X)
            (U := fun e : MeasHom X Y => ∀ x, S (e.toFun x) ↔ s n x) (V := s n) ?_ hn)
            (fun p => by simp [hn])
          refine mIInter (expF X Y) _ (fun x => ?_)
          have hg : (expF X Y).Meas (fun e : MeasHom X Y => S (e.toFun x)) :=
            SigmaGen.base ⟨x, S, hS, rfl⟩
          by_cases hx : s n x
          · exact mcongr _ hg (fun e => by simp [hx])
          · exact mcongr _ ((expF X Y).meas_compl hg) (fun e => by simp [hx])
        · exact mcongr _ (prodSpace (expF X Y) X).meas_empty (fun p => by simp [hn])
      · constructor
        · rintro ⟨n, ⟨-, h⟩, h2⟩
          exact (h p.2).2 h2
        · intro hp
          obtain ⟨n, hn⟩ := hs (fun x => S (p.1.toFun x))
          refine ⟨n, ⟨?_, fun x => by rw [hn]⟩, by rw [hn]; exact hp⟩
          rw [hn]; exact p.1.measurable hS
    · refine ⟨⟨fun z => ⟨fun x => f.toFun (z, x), fun {S} hS => sec1 (f.measurable hS) z⟩,
        fun {S} hS => ?_⟩, fun z x => rfl,
        fun g' hg' => homext _ _ (fun z => homext _ _ (fun x => hg' z x))⟩
      have hS' : SigmaGen (fun S => ∃ x U, Y.Meas U ∧ S = fun e : MeasHom X Y => U (e.toFun x))
        S := hS
      refine spre Z _ ?_ hS'
      rintro R ⟨x, U, hU, rfl⟩
      exact sec2 (f.measurable hU) x

theorem c3 : IsProdPreservingCCC IsFiniteSpace := by
  refine ⟨?_, fun X Y hX hY => ?_, c3exp⟩
  · haveI : Finite unitSpace.Elem := (inferInstance : Finite Unit)
    exact fin_of _
  · haveI := finite_of hX
    have := finite_of hY
    have : Finite (prodSpace X Y).Elem := (inferInstance : Finite (X.Elem × Y.Elem))
    exact fin_of _

theorem c3b : ¬ IsFiniteSpace (indiscreteSpace Nat) := by
  intro h
  have : Finite ℕ := finite_of h
  exact not_finite ℕ

theorem indisc_map {Y : MeasSpace} (hY : IsIndiscrete Y) (Z : MeasSpace) (h : Z.Elem → Y.Elem)
    {S : Y.Elem → Prop} (hS : Y.Meas S) : Z.Meas (fun z => S (h z)) := by
  rcases hY S hS with h0 | h1
  · exact mcongr Z Z.meas_empty (fun z => by simp [h0])
  · exact mcongr Z (muniv Z) (fun z => by simp [h1])

theorem c4 : IsProdPreservingCCC IsIndiscrete := by
  refine ⟨fun S _ => ?_, fun X Y hX hY => ?_, fun X Y hX hY => ?_⟩
  · by_cases h : S ()
    · exact Or.inr (fun x => h)
    · exact Or.inl (fun x => h)
  · intro S hS
    have hS' : SigmaGen (ProdRect X Y) S := hS
    clear hS
    induction hS' with
    | base hs =>
      rcases hs with ⟨U, V, hU, hV, rfl⟩
      rcases hX U hU with h1 | h1
      · exact Or.inl (fun p hp => h1 _ hp.1)
      · rcases hY V hV with h2 | h2
        · exact Or.inl (fun p hp => h2 _ hp.2)
        · exact Or.inr (fun p => ⟨h1 _, h2 _⟩)
    | empty => exact Or.inl (fun _ h => h)
    | compl _ ih =>
      rcases ih with h | h
      · exact Or.inr (fun x => h x)
      · exact Or.inl (fun x hx => hx (h x))
    | @iUnion f _ ih =>
      by_cases h : ∃ n x, f n x
      · rcases h with ⟨n, x, hnx⟩
        refine Or.inr (fun y => ⟨n, ?_⟩)
        rcases ih n with h0 | h1
        · exact False.elim (h0 x hnx)
        · exact h1 y
      · exact Or.inl (fun x hx => h (by rcases hx with ⟨n, hn⟩; exact ⟨n, x, hn⟩))
  · refine ⟨indiscreteSpace (X.Elem → Y.Elem), fun S h => h,
      ⟨fun p => p.1 p.2, fun hS => indisc_map hY _ _ hS⟩, fun Z f =>
        ⟨⟨fun z x => f.toFun (z, x), fun hS => indisc_map (fun S h => h) _ _ hS⟩, fun z x => rfl,
          fun g' hg' => homext _ _ (fun z => funext fun x => hg' z x)⟩⟩

theorem c4b : ¬ IsIndiscrete boolSpace := by
  intro h
  rcases h (fun b => b = true) trivial with h | h
  · exact h true rfl
  · exact absurd (h false) (by simp)

theorem c5 : ¬ (prodSpace (discreteSpace nedomaCarrier) (discreteSpace nedomaCarrier)).Meas
      (fun p => p.1 = p.2) := by
  intro hS
  obtain ⟨A, B, W, -, -, -, hr⟩ := rep hS
  let φ : nedomaCarrier → (ℕ → Bool) × (ℕ → Bool) :=
    fun x => (fun n => decide (A n x), fun n => decide (B n x))
  have hφ : Function.Injective φ := by
    intro x y hxy
    have k1 := hr x x
    have k2 := hr y x
    simp only [Prod.mk.injEq, φ] at hxy
    rw [← hxy.1] at k2
    exact (k2.2 (k1.1 rfl)).symm
  let ψ : (ℕ → Bool) × (ℕ → Bool) → (ℕ → Prop) :=
    fun q n => if n % 2 = 0 then q.1 (n / 2) = true else q.2 (n / 2) = true
  have hψ : Function.Injective ψ := by
    intro q r h
    have e1 : ∀ m, q.1 m = r.1 m := by
      intro m
      have := congrFun h (2 * m)
      simp only [ψ, Nat.mul_mod_right, if_true] at this
      rw [Nat.mul_div_cancel_left m (by norm_num)] at this
      cases hq : q.1 m <;> cases hr' : r.1 m <;> simp_all
    have e2 : ∀ m, q.2 m = r.2 m := by
      intro m
      have := congrFun h (2 * m + 1)
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [ψ, h1, h2, one_ne_zero, if_false] at this
      cases hq : q.2 m <;> cases hr' : r.2 m <;> simp_all
    exact Prod.ext (funext e1) (funext e2)
  exact Function.cantor_injective (fun s : Set (ℕ → Prop) => ψ (φ s)) (hψ.comp hφ)

end PfX

end OMA.S_mo_336924

theorem OMA.solution : type_of% @OMA.S_mo_336924.main :=
  ⟨OMA.S_mo_336924.PfX.c1x, ⟨OMA.S_mo_336924.PfX.c2a, OMA.S_mo_336924.PfX.c2b⟩,
    ⟨OMA.S_mo_336924.PfX.c3, @OMA.S_mo_336924.PfX.fin_of OMA.S_mo_336924.boolSpace (inferInstanceAs (Finite Bool)), OMA.S_mo_336924.PfX.c3b⟩,
    ⟨OMA.S_mo_336924.PfX.c4, fun _ h => h, OMA.S_mo_336924.PfX.c4b⟩, OMA.S_mo_336924.PfX.c5⟩
