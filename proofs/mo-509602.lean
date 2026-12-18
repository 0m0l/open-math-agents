import OMAStatements.S_mo_509602
import Mathlib

/-!
The four pairs are checked directly (lifting against a bijection, image factorization, ...).
For the classification, every OFS puts `z : Empty → Unit`, `c : Bool → Unit` in `L` or in `R`
(factor them and use the uniqueness of lifts). `z ∈ L` forces `R ⊆ bijections`, `c ∈ R` forces
`L ⊆ bijections`, `c ∈ L` forces `R ⊆ injections`, `z ∈ R` forces `L` to reflect emptiness.
In the last case `j : Unit → Bool` also lies in `L` or `R`, giving surjective/injective
(`j ∈ R`) or the fourth system (`j ∈ L`). Factorizations then pin down both classes.
-/

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_509602.main := by
  have liftBij : ∀ {A B X Y : Type} (l : A → B) (r : X → Y), Function.Bijective r →
      OMA.S_mo_509602.Lifts l r := by
    intro A B X Y l r hr u v h
    refine ⟨fun b => (Equiv.ofBijective r hr).symm (v b), ⟨?_, ?_⟩, ?_⟩
    · funext a
      apply hr.1
      show r ((Equiv.ofBijective r hr).symm (v (l a))) = r (u a)
      rw [Equiv.ofBijective_apply_symm_apply r hr]
      exact (congrFun h a).symm
    · funext b
      exact Equiv.ofBijective_apply_symm_apply r hr (v b)
    · rintro d ⟨_, hd⟩
      funext b
      apply hr.1
      show r (d b) = r ((Equiv.ofBijective r hr).symm (v b))
      rw [Equiv.ofBijective_apply_symm_apply r hr]
      exact congrFun hd b
  have liftBijL : ∀ {A B X Y : Type} (l : A → B) (r : X → Y), Function.Bijective l →
      OMA.S_mo_509602.Lifts l r := by
    intro A B X Y l r hl u v h
    refine ⟨fun b => u ((Equiv.ofBijective l hl).symm b), ⟨?_, ?_⟩, ?_⟩
    · funext a
      show u ((Equiv.ofBijective l hl).symm (l a)) = u a
      rw [Equiv.ofBijective_symm_apply_apply l hl]
    · funext b
      show r (u ((Equiv.ofBijective l hl).symm b)) = v b
      have := congrFun h ((Equiv.ofBijective l hl).symm b)
      simp only [Function.comp_apply, Equiv.ofBijective_apply_symm_apply] at this
      exact this
    · rintro d ⟨hd, _⟩
      funext b
      show d b = u ((Equiv.ofBijective l hl).symm b)
      rw [← congrFun hd ((Equiv.ofBijective l hl).symm b), Function.comp_apply,
        Equiv.ofBijective_apply_symm_apply l hl]
  refine ⟨fun L R h => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hiso, hcL, hcR, hfac, hlift⟩ := h
    have Lz : L (Empty.elim : Empty → Unit) → ∀ {X Y : Type} (r : X → Y), R r →
        Function.Bijective r := by
      intro hz X Y r hr
      constructor
      · intro x1 x2 hx
        obtain ⟨_, _, hu⟩ := hlift (Empty.elim : Empty → Unit) r hz hr (fun e => e.elim)
          (fun _ => r x1) (funext fun e => e.elim)
        have e1 := hu (fun _ => x1) ⟨funext fun e => e.elim, rfl⟩
        have e2 := hu (fun _ => x2) ⟨funext fun e => e.elim, funext fun _ => hx.symm⟩
        exact congrFun (e1.trans e2.symm) ()
      · intro y
        obtain ⟨d, ⟨_, hd⟩, _⟩ := hlift (Empty.elim : Empty → Unit) r hz hr (fun e => e.elim)
          (fun _ => y) (funext fun e => e.elim)
        exact ⟨d (), congrFun hd ()⟩
    have Rz : R (Empty.elim : Empty → Unit) → ∀ {A B : Type} (l : A → B), L l → IsEmpty A →
        IsEmpty B := by
      intro hz A B l hl hA
      obtain ⟨d, _, _⟩ := hlift l (Empty.elim : Empty → Unit) hl hz (fun a => (hA.false a).elim)
        (fun _ => ()) (funext fun _ => rfl)
      exact ⟨fun b => (d b).elim⟩
    have Rc : R (fun _ : Bool => ()) → ∀ {A B : Type} (l : A → B), L l →
        Function.Bijective l := by
      intro hc A B l hl
      constructor
      · intro a1 a2 h12
        obtain ⟨d, ⟨hd, _⟩, _⟩ := hlift l (fun _ : Bool => ()) hl hc (fun a => decide (a = a1))
          (fun _ => ()) (funext fun _ => rfl)
        have h1 := congrFun hd a1
        have h2 := congrFun hd a2
        simp only [Function.comp_apply] at h1 h2
        have : decide (a2 = a1) = true := by
          rw [← h2, ← h12, h1]
          simp
        exact (of_decide_eq_true this).symm
      · obtain ⟨_, _, hu⟩ := hlift l (fun _ : Bool => ()) hl hc (fun _ => true)
          (fun _ => ()) (funext fun _ => rfl)
        have e1 := hu (fun _ => true) ⟨rfl, funext fun _ => rfl⟩
        have e2 := hu (fun b => decide (∃ a, l a = b))
          ⟨funext fun a => decide_eq_true ⟨a, rfl⟩, funext fun _ => rfl⟩
        intro b
        exact of_decide_eq_true (congrFun (e2.trans e1.symm) b)
    have Lc : L (fun _ : Bool => ()) → ∀ {X Y : Type} (r : X → Y), R r →
        Function.Injective r := by
      intro hc X Y r hr x1 x2 hx
      obtain ⟨_, ⟨hd, _⟩, _⟩ := hlift (fun _ : Bool => ()) r hc hr (fun b => cond b x1 x2)
        (fun _ => r x1) (funext fun b => by
          cases b with
          | false => exact hx.symm
          | true => rfl)
      exact (congrFun hd true).symm.trans (congrFun hd false)
    have Rj : R (fun _ : Unit => true) → ∀ {A B : Type} (l : A → B), L l →
        Function.Surjective l := by
      intro hj A B l hl
      obtain ⟨_, ⟨_, hd⟩, _⟩ := hlift l (fun _ : Unit => true) hl hj (fun _ => ())
        (fun b => decide (∃ a, l a = b)) (funext fun a => (decide_eq_true ⟨a, rfl⟩).symm)
      intro b
      exact of_decide_eq_true (congrFun hd b).symm
    have Lj : L (fun _ : Unit => true) → ∀ {X Y : Type} (r : X → Y), R r → Nonempty X →
        Function.Surjective r := by
      intro hj X Y r hr hX y
      obtain ⟨x0⟩ := hX
      obtain ⟨d, ⟨_, hd⟩, _⟩ := hlift (fun _ : Unit => true) r hj hr (fun _ => x0)
        (fun b => cond b (r x0) y) (funext fun _ => rfl)
      exact ⟨d false, congrFun hd false⟩
    have Dz : L (Empty.elim : Empty → Unit) ∨ R (Empty.elim : Empty → Unit) := by
      obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac (Empty.elim : Empty → Unit)
      by_cases hX : Nonempty X
      · left
        obtain ⟨x0⟩ := hX
        obtain ⟨_, _, hu⟩ := hlift l r hl hr l r rfl
        have e1 := hu id ⟨funext fun e => e.elim, rfl⟩
        have e2 := hu (fun _ => x0) ⟨funext fun e => e.elim, funext fun _ => rfl⟩
        have hx : ∀ x, x = x0 := fun x => (congrFun e1 x).trans (congrFun e2 x).symm
        have hb : Function.Bijective r :=
          ⟨fun x1 x2 _ => (hx x1).trans (hx x2).symm, fun _ => ⟨x0, rfl⟩⟩
        have := hcL l r hl (hiso r hb).1
        rwa [hlr] at this
      · right
        have hb : Function.Bijective l := ⟨fun e => e.elim, fun x => (hX ⟨x⟩).elim⟩
        have := hcR l r (hiso l hb).2 hr
        rwa [hlr] at this
    have Dc : L (fun _ : Bool => ()) ∨ R (fun _ : Bool => ()) := by
      obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac (fun _ : Bool => ())
      by_cases hX : ∀ x1 x2 : X, x1 = x2
      · left
        have hb : Function.Bijective r := ⟨fun x1 x2 _ => hX x1 x2, fun _ => ⟨l true, rfl⟩⟩
        have := hcL l r hl (hiso r hb).1
        rwa [hlr] at this
      · right
        obtain ⟨x1, x2, hne⟩ : ∃ x1 x2 : X, x1 ≠ x2 := by
          by_contra hc
          exact hX fun a b => by_contra fun h => hc ⟨a, b, h⟩
        have hne' : l true ≠ l false := by
          intro heq
          obtain ⟨_, ⟨hd, _⟩, _⟩ := hlift l r hl hr (fun b => cond b x1 x2) (fun _ => ())
            (funext fun _ => rfl)
          have h1 := congrFun hd true
          have h2 := congrFun hd false
          simp only [Function.comp_apply, cond_true, cond_false] at h1 h2
          rw [heq, h2] at h1
          exact hne h1.symm
        have hinj : Function.Injective l := fun a b hab => by
          cases a <;> cases b
          · rfl
          · exact absurd hab.symm hne'
          · exact absurd hab hne'
          · rfl
        have hsurj : Function.Surjective l := by
          obtain ⟨_, _, hu⟩ := hlift l r hl hr l r rfl
          have e1 := hu id ⟨rfl, rfl⟩
          have e2 := hu (fun x => if ∃ b, l b = x then x else l true)
            ⟨funext fun b => if_pos ⟨b, rfl⟩, funext fun _ => rfl⟩
          intro x
          by_contra hx
          have := (congrFun e2 x).trans (congrFun e1 x).symm
          simp only [hx, if_false, id] at this
          exact hx ⟨true, this⟩
        have := hcR l r (hiso l ⟨hinj, hsurj⟩).2 hr
        rwa [hlr] at this
    have Dj : (∀ {X Y : Type} (r : X → Y), R r → Function.Injective r) →
        L (fun _ : Unit => true) ∨ R (fun _ : Unit => true) := by
      intro Rinj
      obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac (fun _ : Unit => true)
      by_cases hs : Function.Surjective r
      · left
        have := hcL l r hl (hiso r ⟨Rinj r hr, hs⟩).1
        rwa [hlr] at this
      · right
        rw [Function.Surjective, not_forall] at hs
        obtain ⟨b, hb⟩ := hs
        have key : ∀ p q c : Bool, p ≠ c → q ≠ c → p = q := by decide
        have hsub : ∀ x1 x2 : X, x1 = x2 := fun x1 x2 =>
          Rinj r hr (key (r x1) (r x2) b (fun h => hb ⟨x1, h⟩) (fun h => hb ⟨x2, h⟩))
        have hlb : Function.Bijective l := ⟨fun _ _ _ => rfl, fun x => ⟨(), hsub _ _⟩⟩
        have := hcR l r (hiso l hlb).2 hr
        rwa [hlr] at this
    rcases Dz with hz | hz
    · rcases Dc with hc | hc
      · left
        intro A B f
        refine ⟨?_, ⟨Lz hz f, fun hf => (hiso f hf).2⟩⟩
        obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac f
        have := hcL l r hl (hiso r (Lz hz r hr)).1
        rwa [hlr] at this
      · exfalso
        have := Lz hz _ hc
        exact absurd (this.1 rfl : true = false) (by decide)
    · rcases Dc with hc | hc
      · have Rinj : ∀ {X Y : Type} (r : X → Y), R r → Function.Injective r :=
          fun r hr => Lc hc r hr
        rcases Dj Rinj with hj | hj
        · right; right; right
          have Rch : ∀ {X Y : Type} (r : X → Y), R r → Function.Bijective r ∨ IsEmpty X := by
            intro X Y r hr
            by_cases hX : Nonempty X
            · exact Or.inl ⟨Rinj r hr, Lj hj r hr hX⟩
            · exact Or.inr (not_nonempty_iff.mp hX)
          intro A B f
          refine ⟨⟨fun hf hB => ?_, fun hf => ?_⟩, ⟨Rch f, ?_⟩⟩
          · by_contra hA
            obtain ⟨b⟩ := hB
            exact (Rz hz f hf (not_nonempty_iff.mp hA)).false b
          · obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac f
            rcases Rch r hr with hb | hX
            · have := hcL l r hl (hiso r hb).1
              rwa [hlr] at this
            · have hA : IsEmpty A := ⟨fun a => hX.false (l a)⟩
              have hB : IsEmpty B := ⟨fun b => by
                obtain ⟨a⟩ := hf ⟨b⟩
                exact hA.false a⟩
              exact (hiso f ⟨fun a => (hA.false a).elim, fun b => (hB.false b).elim⟩).1
          · rintro (hb | hA)
            · exact (hiso f hb).2
            · obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac f
              have hX := Rz hz l hl hA
              have := hcR l r (hiso l ⟨fun a => (hA.false a).elim,
                fun x => (hX.false x).elim⟩).2 hr
              rwa [hlr] at this
        · right; right; left
          intro A B f
          refine ⟨⟨Rj hj f, fun hs => ?_⟩, ⟨Rinj f, fun hi => ?_⟩⟩
          · obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac f
            have hs' : Function.Surjective r := fun y => by
              obtain ⟨a, ha⟩ := hs y
              exact ⟨l a, by rw [← ha, ← hlr]; rfl⟩
            have := hcL l r hl (hiso r ⟨Rinj r hr, hs'⟩).1
            rwa [hlr] at this
          · obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac f
            have hli : Function.Injective l := fun a1 a2 h => hi (by
              rw [← hlr]
              exact congrArg r h)
            have := hcR l r (hiso l ⟨hli, Rj hj l hl⟩).2 hr
            rwa [hlr] at this
      · right; left
        intro A B f
        refine ⟨⟨Rc hc f, fun hf => (hiso f hf).1⟩, ?_⟩
        obtain ⟨X, l, r, hl, hr, hlr⟩ := hfac f
        have := hcR l r (hiso l (Rc hc l hl)).2 hr
        rwa [hlr] at this
  · unfold OMA.S_mo_509602.IsOFS
    refine ⟨fun _ hf => ⟨trivial, hf⟩, fun _ _ _ _ => trivial, fun _ _ hf hg => hg.comp hf,
      fun f => ⟨_, f, id, trivial, Function.bijective_id, rfl⟩,
      fun l r _ hr => liftBij l r hr⟩
  · unfold OMA.S_mo_509602.IsOFS
    refine ⟨fun _ hf => ⟨hf, trivial⟩, fun _ _ hf hg => hg.comp hf, fun _ _ _ _ => trivial,
      fun f => ⟨_, id, f, Function.bijective_id, trivial, rfl⟩,
      fun l r hl _ => liftBijL l r hl⟩
  · unfold OMA.S_mo_509602.IsOFS
    refine ⟨fun _ hf => ⟨hf.2, hf.1⟩, fun _ _ hf hg => hg.comp hf, fun _ _ hf hg => hg.comp hf,
      fun f => ⟨Set.range f, Set.rangeFactorization f, Subtype.val,
        Set.rangeFactorization_surjective, Subtype.val_injective, rfl⟩,
      fun l r hl hr u v h => ?_⟩
    refine ⟨fun b => u (Function.surjInv hl b), ⟨?_, ?_⟩, ?_⟩
    · funext a
      apply hr
      show r (u (Function.surjInv hl (l a))) = r (u a)
      have h1 := congrFun h (Function.surjInv hl (l a))
      have h2 := congrFun h a
      simp only [Function.comp_apply, Function.surjInv_eq hl] at h1 h2
      rw [h1, h2]
    · funext b
      have h1 := congrFun h (Function.surjInv hl b)
      simp only [Function.comp_apply, Function.surjInv_eq hl] at h1
      exact h1
    · rintro d ⟨hd, _⟩
      funext b
      show d b = u (Function.surjInv hl b)
      rw [← congrFun hd (Function.surjInv hl b), Function.comp_apply, Function.surjInv_eq hl]
  · unfold OMA.S_mo_509602.IsOFS
    refine ⟨fun f hf => ⟨fun ⟨b⟩ => ⟨(hf.2 b).choose⟩, Or.inl hf⟩,
      fun _ _ hf hg => fun hC => hf (hg hC), fun f g hf hg => ?_, fun {A B} f => ?_,
      fun {A B X Y} l r hl hr => ?_⟩
    · rcases hf with hf | hA
      · rcases hg with hg | hB
        · exact Or.inl (hg.comp hf)
        · exact Or.inr ⟨fun a => hB.false (f a)⟩
      · exact Or.inr hA
    · by_cases hA : Nonempty A
      · exact ⟨_, f, id, fun _ => hA, Or.inl Function.bijective_id, rfl⟩
      · exact ⟨_, id, f, fun h => h, Or.inr (not_nonempty_iff.mp hA), rfl⟩
    · rcases hr with hr | hX
      · exact liftBij l r hr
      · intro u v _
        have hA : IsEmpty A := ⟨fun a => hX.false (u a)⟩
        have hB : IsEmpty B := ⟨fun b => by
          obtain ⟨a⟩ := hl ⟨b⟩
          exact hA.false a⟩
        exact ⟨fun b => (hB.false b).elim, ⟨funext fun a => (hA.false a).elim,
          funext fun b => (hB.false b).elim⟩, fun _ _ => funext fun b => (hB.false b).elim⟩
