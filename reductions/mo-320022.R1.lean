import OMAStatements.S_mo_320022

/-!
Credit: @bigdegenenergy.

The separated-action case has finite witnesses built from two commuting coordinate
shifts. The remaining hypothesis is a structural cover question for finitely
generated Yang–Baxter algebras outside that case.
-/

namespace OMA.R_mo_320022_R1

open OMA.S_mo_320022 (YBTerm IsYangBaxter)
open scoped Function

/-- Any failed identity for commuting separated actions has a finite witness of the same form. -/
def H1 : Prop :=
  ∀ (X : Type) (a b : X → X), Function.Commute a b →
    ∀ (s t : YBTerm) (ρ : ℕ → X),
      s.eval (fun _ y => a y) (fun x _ => b x) ρ ≠
        t.eval (fun _ y => a y) (fun x _ => b x) ρ →
      ∃ (D : Type) (_ : Finite D) (c d : D → D) (σ : ℕ → D),
        Function.Commute c d ∧
          s.eval (fun _ y => c y) (fun x _ => d x) σ ≠
            t.eval (fun _ y => c y) (fun x _ => d x) σ

/-- Each finitely generated algebra not of separated-action form admits a surjective
homomorphism from a residually finite Yang–Baxter algebra. The assignment of finite
range in the premise enumerates a finite generating set. -/
def H2 : Prop :=
  ∀ (X : Type) (f g : X → X → X), IsYangBaxter f g →
    (∃ ρ : ℕ → X, (Set.range ρ).Finite ∧
      Function.Surjective (fun u : YBTerm => u.eval f g ρ)) →
    (¬ ∃ a b : X → X, Function.Commute a b ∧
      f = (fun _ y => a y) ∧ g = (fun x _ => b x)) →
    ∃ (Y : Type) (F G : Y → Y → Y) (π : Y → X),
      IsYangBaxter F G ∧ Function.Surjective π ∧
      (∀ x y, π (F x y) = f (π x) (π y)) ∧
      (∀ x y, π (G x y) = g (π x) (π y)) ∧
      ∀ p q : Y, p ≠ q →
        ∃ (D : Type) (_ : Finite D) (F' G' : D → D → D) (h : Y → D),
          IsYangBaxter F' G' ∧
          (∀ x y, h (F x y) = F' (h x) (h y)) ∧
          (∀ x y, h (G x y) = G' (h x) (h y)) ∧ h p ≠ h q

theorem map_eval {X Y : Type} (f g : X → X → X) (F G : Y → Y → Y)
    (p : X → Y) (hf : ∀ x y, p (f x y) = F (p x) (p y))
    (hg : ∀ x y, p (g x y) = G (p x) (p y)) (ρ : ℕ → X) (u : YBTerm) :
    p (u.eval f g ρ) = u.eval F G (p ∘ ρ) := by
  induction u with
  | var i => rfl
  | opF s t hs ht => simp only [YBTerm.eval, hf, hs, ht]
  | opG s t hs ht => simp only [YBTerm.eval, hg, hs, ht]

private theorem separated_yb {X : Type} {a b : X → X} (h : Function.Commute a b) :
    IsYangBaxter (fun _ y => a y) (fun x _ => b x) :=
  ⟨fun _ _ _ => rfl, fun _ y _ => (h y).symm, fun _ _ _ => rfl⟩

/-- The free pair of commuting shifts on the variables has carrier `ℕ × ℕ × ℕ`.
To distinguish two of its elements, retain a single bit of the variable index
and cap both shift counts above the counts in those elements. -/
theorem separatedCase : H1 := by
  classical
  intro X a b hab s t ρ hne
  let A := ℕ × ℕ × ℕ
  let l : A → A := fun x => (x.1, x.2.1 + 1, x.2.2)
  let r : A → A := fun x => (x.1, x.2.1, x.2.2 + 1)
  let ι : ℕ → A := fun i => (i, 0, 0)
  let lift : A → X := fun x => a^[x.2.1] (b^[x.2.2] (ρ x.1))
  have hl (x : A) : lift (l x) = a (lift x) := by
    change a^[x.2.1 + 1] (b^[x.2.2] (ρ x.1)) = _
    rw [Function.iterate_succ_apply']
  have hr (x : A) : lift (r x) = b (lift x) := by
    change a^[x.2.1] (b^[x.2.2 + 1] (ρ x.1)) = b (a^[x.2.1] (b^[x.2.2] (ρ x.1)))
    rw [Function.iterate_succ_apply']
    exact hab.iterate_left x.2.1 _
  let p := s.eval (fun _ y => l y) (fun x _ => r x) ι
  let q := t.eval (fun _ y => l y) (fun x _ => r x) ι
  have hpq : p ≠ q := by
    intro heq
    apply hne
    have H (u : YBTerm) := map_eval (fun _ y => l y) (fun x _ => r x)
      (fun _ y => a y) (fun x _ => b x) lift (fun _ => hl) (fun x _ => hr x) ι u
    exact (H s).symm.trans ((congrArg lift heq).trans (H t))
  let N := max (max p.2.1 q.2.1) (max p.2.2 q.2.2)
  let D := Bool × Fin (N + 1) × Fin (N + 1)
  let tag : ℕ → Bool := fun i => if i = p.1 then true else false
  let cut : ℕ → Fin (N + 1) := fun k => ⟨min k N, Nat.lt_succ_of_le (min_le_right k N)⟩
  let c : D → D := fun x => (x.1, cut (x.2.1.val + 1), x.2.2)
  let d : D → D := fun x => (x.1, x.2.1, cut (x.2.2.val + 1))
  let proj : A → D := fun x => (tag x.1, cut x.2.1, cut x.2.2)
  have hcut (k : ℕ) : cut (k + 1) = cut ((cut k).val + 1) := by
    apply Fin.ext
    change min (k + 1) N = min (min k N + 1) N
    by_cases hk : k ≤ N
    · rw [min_eq_left hk]
    · have hNk : N ≤ k := by omega
      rw [min_eq_right hNk, min_eq_right (show N ≤ k + 1 by omega),
        min_eq_right (Nat.le_succ N)]
  have hpl (x : A) : proj (l x) = c (proj x) := by
    change (tag x.1, cut (x.2.1 + 1), cut x.2.2) = _
    rw [hcut]
  have hpr (x : A) : proj (r x) = d (proj x) := by
    change (tag x.1, cut x.2.1, cut (x.2.2 + 1)) = _
    rw [hcut]
  have hproj : proj p ≠ proj q := by
    intro heq
    apply hpq
    have hi : p.1 = q.1 := by
      have hh := congrArg Prod.fst heq
      by_contra hn
      simp [proj, tag, Ne.symm hn] at hh
    have ha : p.2.1 = q.2.1 := by
      have hh := congrArg (fun x : D => x.2.1.val) heq
      change min p.2.1 N = min q.2.1 N at hh
      have h₁ : p.2.1 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      have h₂ : q.2.1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
      simpa only [min_eq_left h₁, min_eq_left h₂] using hh
    have hb : p.2.2 = q.2.2 := by
      have hh := congrArg (fun x : D => x.2.2.val) heq
      change min p.2.2 N = min q.2.2 N at hh
      have h₁ : p.2.2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have h₂ : q.2.2 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
      simpa only [min_eq_left h₁, min_eq_left h₂] using hh
    exact Prod.ext hi (Prod.ext ha hb)
  refine ⟨D, inferInstance, c, d, proj ∘ ι, fun _ => rfl, ?_⟩
  have H (u : YBTerm) := map_eval (fun _ y => l y) (fun x _ => r x)
    (fun _ y => c y) (fun x _ => d x) proj (fun _ => hpl) (fun x _ => hpr x) ι u
  exact fun heq => hproj ((H s).trans (heq.trans (H t).symm))

private theorem term_eval_bound (t : YBTerm) :
    ∃ N : ℕ, ∀ (X : Type) (f g : X → X → X) (ρ σ : ℕ → X),
      (∀ n ≤ N, ρ n = σ n) → t.eval f g ρ = t.eval f g σ := by
  induction t with
  | var i => exact ⟨i, fun _ _ _ _ _ h => h i le_rfl⟩
  | opF s t hs ht =>
      obtain ⟨m, hm⟩ := hs
      obtain ⟨n, hn⟩ := ht
      refine ⟨max m n, ?_⟩
      intro X f g ρ σ h
      simp only [YBTerm.eval, hm X f g ρ σ (fun i hi => h i (hi.trans (le_max_left m n))),
        hn X f g ρ σ (fun i hi => h i (hi.trans (le_max_right m n)))]
  | opG s t hs ht =>
      obtain ⟨m, hm⟩ := hs
      obtain ⟨n, hn⟩ := ht
      refine ⟨max m n, ?_⟩
      intro X f g ρ σ h
      simp only [YBTerm.eval, hm X f g ρ σ (fun i hi => h i (hi.trans (le_max_left m n))),
        hn X f g ρ σ (fun i hi => h i (hi.trans (le_max_right m n)))]

/-- Work in the subalgebra generated by the variables needed for the two terms.
If it is not a separated action, lift the assignment through the cover and use
residual finiteness there. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_320022.main := by
  classical
  intro h1 h2 s t hFin X f g hX ρ
  by_contra hne
  obtain ⟨m, hm⟩ := term_eval_bound s
  obtain ⟨n, hn⟩ := term_eval_bound t
  let N := max m n
  let σ : ℕ → X := fun i => ρ (min i N)
  have hσ (i : ℕ) (hi : i ≤ N) : σ i = ρ i := by simp only [σ, min_eq_left hi]
  let Y := {x : X // x ∈ Set.range (fun u : YBTerm => u.eval f g σ)}
  let F : Y → Y → Y := fun x y => ⟨f x.val y.val, by
    obtain ⟨u, hu⟩ := x.property
    obtain ⟨v, hv⟩ := y.property
    exact ⟨YBTerm.opF u v, by simpa only [YBTerm.eval] using congrArg₂ f hu hv⟩⟩
  let G : Y → Y → Y := fun x y => ⟨g x.val y.val, by
    obtain ⟨u, hu⟩ := x.property
    obtain ⟨v, hv⟩ := y.property
    exact ⟨YBTerm.opG u v, by simpa only [YBTerm.eval] using congrArg₂ g hu hv⟩⟩
  let τ : ℕ → Y := fun i => ⟨σ i, ⟨YBTerm.var i, rfl⟩⟩
  have hEval (u : YBTerm) : (u.eval F G τ).val = u.eval f g σ :=
    map_eval F G f g Subtype.val (fun _ _ => rfl) (fun _ _ => rfl) τ u
  have hY : IsYangBaxter F G :=
    ⟨fun x y z => Subtype.ext (hX.1 x.val y.val z.val),
      fun x y z => Subtype.ext (hX.2.1 x.val y.val z.val),
      fun x y z => Subtype.ext (hX.2.2 x.val y.val z.val)⟩
  have hneY : s.eval F G τ ≠ t.eval F G τ := by
    intro heq
    apply hne
    calc
      s.eval f g ρ = s.eval f g σ := (hm X f g σ ρ (fun i hi => hσ i (hi.trans (le_max_left m n)))).symm
      _ = t.eval f g σ := (hEval s).symm.trans ((congrArg Subtype.val heq).trans (hEval t))
      _ = t.eval f g ρ := hn X f g σ ρ (fun i hi => hσ i (hi.trans (le_max_right m n)))
  by_cases hsep : ∃ a b : Y → Y, Function.Commute a b ∧
      F = (fun _ y => a y) ∧ G = (fun x _ => b x)
  · obtain ⟨a, b, hab, hF, hG⟩ := hsep
    rw [hF, hG] at hneY
    obtain ⟨D, hD, c, d, ι, hcd, hdif⟩ := h1 Y a b hab s t τ hneY
    exact hdif (hFin D _ _ (separated_yb hcd) ι)
  · have hgen : ∃ ι : ℕ → Y, (Set.range ι).Finite ∧
        Function.Surjective (fun u : YBTerm => u.eval F G ι) := by
      refine ⟨τ, ?_, ?_⟩
      · have heq : Set.range τ = Set.range (fun i : Fin (N + 1) => τ i.val) := by
          ext y
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩, ?_⟩
            apply Subtype.ext
            change σ (min i N) = ρ (min i N)
            exact hσ _ (min_le_right i N)
          · rintro ⟨i, rfl⟩
            exact ⟨i.val, rfl⟩
        rw [heq]
        exact Set.finite_range _
      · intro y
        obtain ⟨u, hu⟩ := y.property
        exact ⟨u, Subtype.ext ((hEval u).trans hu)⟩
    obtain ⟨W, A, B, π, _, hπ, hA, hB, hres⟩ := h2 Y F G hY hgen hsep
    let v : ℕ → W := fun i => Classical.choose (hπ (τ i))
    have hv : π ∘ v = τ := funext fun i => Classical.choose_spec (hπ (τ i))
    have hneW : s.eval A B v ≠ t.eval A B v := by
      intro heq
      apply hneY
      have H (u : YBTerm) := map_eval A B F G π hA hB v u
      rw [hv] at H
      exact (H s).symm.trans ((congrArg π heq).trans (H t))
    obtain ⟨D, hD, C, E, ψ, hYB, hC, hE, hdistinct⟩ := hres _ _ hneW
    apply hdistinct
    have H (u : YBTerm) := map_eval A B C E ψ hC hE v u
    exact (H s).trans ((hFin D C E hYB (ψ ∘ v)).trans (H t).symm)

end OMA.R_mo_320022_R1
