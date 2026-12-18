import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.PUnit

namespace OMA.S_mo_296519

/-!
# Realizing the 0-th Postnikov Truncation in Symmetric Spectra

We formalize the question of whether there exists a strict natural map of symmetric spectra
$E \to H\pi_0 E$ (into the reduced linearization model $HA = \tilde{A}(\mathbb{S})$) realizing
the $0$-th Postnikov truncation $E \to P_0 E$ in the stable homotopy category:

1. **Sphere spectrum positive case**: Constructing pointed simplicial sets, smash products,
   simplicial spheres $S^n = (S^1)^{\wedge n}$, symmetric spectra, the sphere symmetric
   spectrum $\mathbb{S}$, the reduced $A$-linearization Eilenberg-MacLane spectrum
   $HA = \tilde{A}(\mathbb{S})$, and the strict Hurewicz morphism $h : \mathbb{S} \to H\mathbb{Z}$
   inducing $\deg_2(h_\sharp(z_2)) = 1$ on $\tilde{H}_2(S^2; \mathbb{Z}) \cong \mathbb{Z}$.
2. **Non-cofibrant ($\Sigma_2$-equivariance) obstruction**: On $(H\mathbb{Z})_2 = \tilde{\mathbb{Z}}(S^2)$,
   the transposition $\tau \in \Sigma_2$ acts by $-1$ on $\tilde{H}_2(S^2; \mathbb{Z}) \cong \mathbb{Z}$,
   whereas on $S^2_{\mathrm{triv}}$ it acts by $+1$. Consequently, every $\Sigma_2$-equivariant
   pointed simplicial map $S^2_{\mathrm{triv}} \to \tilde{\mathbb{Z}}(S^2)$ induces the zero map
   on $\tilde{H}_2$, so no strict morphism of symmetric spectra from a spectrum with level-2
   space $S^2_{\mathrm{triv}}$ to $H\mathbb{Z}$ can realize the $0$-th Postnikov truncation.
3. **Cofibrant naturality obstruction**: Even for cofibrant connective symmetric spectra
   (modeled at level 1 by the pointed contractible intervals $I, I^{\mathrm{op}}$ and the
   pointed 2-gon circle $S^1_{(2)}$ with $\tilde{H}_1(S^1_{(2)}) \cong \mathbb{Z}$), any natural
   transformation $\eta_E : E \to H(\pi_0 E)$ into a strict model $H$ with $H(0)$ terminal
   (such as $HA = \tilde{A}(\mathbb{S})$) must vanish on both edges of $S^1_{(2)}$ and hence
   induce the zero map on $\tilde{H}_1(S^1_{(2)})$.
4. **Positive functorial construction via a different model**: On $\mathbb{Z}$-graded chain
   complexes (the Dold-Kan / $H\mathbb{Z}$-module model), the canonical $0$-th Postnikov
   truncation $p_C : C \to \tau_{\le 0} C$ is strictly natural, induces an isomorphism on
   $H_0$, kills $H_n$ for all $n > 0$, preserves $H_n$ for all $n < 0$ (making $\tau_{\le 0} C$
   an Eilenberg-MacLane model for connective $C$), and resolves the $S^1_{(2)}$ obstruction
   by keeping $\tau_{\le 0}$ weakly contractible yet non-terminal on $I$.
-/

/-! ### 1. Pointed simplicial sets, smash products, reduced linearization, and symmetric spectra -/

/-- A pointed simplicial set: a contravariant functor from $\Delta$ to pointed sets. -/
structure PointedSSet where
  simplex : ℕ → Type
  pt : ∀ q, simplex q
  map : ∀ {m n}, (Fin (m + 1) →o Fin (n + 1)) → simplex n → simplex m
  map_id : ∀ {n} (x : simplex n), map OrderHom.id x = x
  map_comp : ∀ {k m n} (f : Fin (k + 1) →o Fin (m + 1)) (g : Fin (m + 1) →o Fin (n + 1))
    (x : simplex n), map (g.comp f) x = map f (map g x)
  map_pt : ∀ {m n} (f : Fin (m + 1) →o Fin (n + 1)), map f (pt n) = pt m

/-- A morphism of pointed simplicial sets. -/
structure PointedSSetMap (X Y : PointedSSet) where
  toFun : ∀ q, X.simplex q → Y.simplex q
  map_pt : ∀ q, toFun q (X.pt q) = Y.pt q
  map_sim : ∀ {m n} (f : Fin (m + 1) →o Fin (n + 1)) (x : X.simplex n),
    toFun m (X.map f x) = Y.map f (toFun n x)

/-- Composition of morphisms of pointed simplicial sets. -/
def PointedSSetMap.comp {X Y Z : PointedSSet}
    (g : PointedSSetMap Y Z) (f : PointedSSetMap X Y) : PointedSSetMap X Z where
  toFun q x := g.toFun q (f.toFun q x)
  map_pt q := by rw [f.map_pt, g.map_pt]
  map_sim h x := by rw [f.map_sim, g.map_sim]

/-- A pointed simplicial set is strictly terminal if every simplex equals the basepoint. -/
def IsTerminalSSet (X : PointedSSet) : Prop :=
  ∀ q (x : X.simplex q), x = X.pt q

/-- Smash product $X \wedge Y$ of pointed simplicial sets. -/
noncomputable def smash (X Y : PointedSSet) : PointedSSet where
  simplex q := Option ({ x : X.simplex q // x ≠ X.pt q } × { y : Y.simplex q // y ≠ Y.pt q })
  pt _ := none
  map {m n} f := fun
    | none => none
    | some (⟨x, _⟩, ⟨y, _⟩) =>
        open Classical in
        if hx : X.map f x = X.pt m then none
        else if hy : Y.map f y = Y.pt m then none
        else some (⟨X.map f x, hx⟩, ⟨Y.map f y, hy⟩)
  map_id {n} p := by
    cases p with
    | none => rfl
    | some xy =>
        rcases xy with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        simp only [X.map_id, Y.map_id, hx, hy, ↓reduceDIte]
  map_comp {k m n} f g p := by
    cases p with
    | none => rfl
    | some xy =>
        rcases xy with ⟨⟨x, _⟩, ⟨y, _⟩⟩
        by_cases hgx : X.map g x = X.pt m
        · have hfgx : X.map (g.comp f) x = X.pt k := by rw [X.map_comp, hgx, X.map_pt]
          simp only [hgx, hfgx, ↓reduceDIte]
        · by_cases hgy : Y.map g y = Y.pt m
          · have hfgy : Y.map (g.comp f) y = Y.pt k := by rw [Y.map_comp, hgy, Y.map_pt]
            by_cases hfgx : X.map (g.comp f) x = X.pt k
            · simp only [hgx, hgy, hfgx, ↓reduceDIte]
            · simp only [hgx, hgy, hfgx, hfgy, ↓reduceDIte]
          · simp only [hgx, hgy, ↓reduceDIte]
            by_cases hfgx : X.map (g.comp f) x = X.pt k
            · have hfgx' : X.map f (X.map g x) = X.pt k := by rw [← X.map_comp]; exact hfgx
              simp only [hfgx, hfgx', ↓reduceDIte]
            · have hfgx' : X.map f (X.map g x) ≠ X.pt k := by rw [← X.map_comp]; exact hfgx
              by_cases hfgy : Y.map (g.comp f) y = Y.pt k
              · have hfgy' : Y.map f (Y.map g y) = Y.pt k := by rw [← Y.map_comp]; exact hfgy
                simp only [hfgx, hfgx', hfgy, hfgy', ↓reduceDIte]
              · have hfgy' : Y.map f (Y.map g y) ≠ Y.pt k := by rw [← Y.map_comp]; exact hfgy
                simp only [hfgx', hfgy', ↓reduceDIte, X.map_comp, Y.map_comp]
  map_pt _ := rfl

/-- Non-constant monotone maps $\mathrm{Fin}(q+1) \to_o \mathrm{Fin}\, 2$. -/
abbrev NonConstTwo (q : ℕ) : Type :=
  { α : Fin (q + 1) →o Fin 2 // α 0 = 0 ∧ α (Fin.last q) = 1 }

/-- The minimal simplicial circle $S^1 = \Delta^1 / \partial\Delta^1$. -/
def circleSSet : PointedSSet where
  simplex q := Option (NonConstTwo q)
  pt _ := none
  map {m n} f := fun
    | none => none
    | some ⟨α, _⟩ =>
        if h : α (f 0) = 0 ∧ α (f (Fin.last m)) = 1 then
          some ⟨α.comp f, h⟩
        else none
  map_id {n} p := by
    cases p with
    | none => rfl
    | some α =>
        rcases α with ⟨α, hα⟩
        exact dif_pos hα
  map_comp {k m n} f g p := by
    cases p with
    | none => rfl
    | some α =>
        rcases α with ⟨α, _⟩
        dsimp only
        by_cases hg : α (g 0) = 0 ∧ α (g (Fin.last m)) = 1
        · rw [dif_pos hg]
          rfl
        · rw [dif_neg hg]
          have hfg : ¬ (α (g (f 0)) = 0 ∧ α (g (f (Fin.last k))) = 1) := by
            intro h
            apply hg
            have hm0 : α (g 0) ≤ α (g (f 0)) := α.monotone (g.monotone (Fin.zero_le _))
            have hm1 : α (g (f (Fin.last k))) ≤ α (g (Fin.last m)) :=
              α.monotone (g.monotone (Fin.le_last _))
            rw [h.1] at hm0
            rw [h.2] at hm1
            exact ⟨Fin.le_zero_iff.mp hm0, le_antisymm (Fin.le_last _) hm1⟩
          exact dif_neg hfg
  map_pt _ := rfl

/-- The simplicial $n$-sphere $S^n = (S^1)^{\wedge n}$. -/
def sphereSSet (n : ℕ) : PointedSSet where
  simplex q := Option (Fin n → NonConstTwo q)
  pt _ := none
  map {m l} f := fun
    | none => none
    | some α =>
        if h : ∀ i : Fin n,
            (α i).1 (f 0) = 0 ∧ (α i).1 (f (Fin.last m)) = 1 then
          some (fun i => ⟨(α i).1.comp f, h i⟩)
        else none
  map_id {l} p := by
    cases p with
    | none => rfl
    | some α =>
        dsimp only
        have h : ∀ i : Fin n,
            (α i).1 (OrderHom.id 0) = 0 ∧ (α i).1 (OrderHom.id (Fin.last l)) = 1 :=
          fun i => (α i).2
        rw [dif_pos h]
        congr 1
  map_comp {k m l} f g p := by
    cases p with
    | none => rfl
    | some α =>
        dsimp only
        by_cases hg : ∀ i : Fin n,
            (α i).1 (g 0) = 0 ∧ (α i).1 (g (Fin.last m)) = 1
        · rw [dif_pos hg]
          rfl
        · rw [dif_neg hg]
          have hfg : ¬ (∀ i : Fin n,
              (α i).1 (g (f 0)) = 0 ∧ (α i).1 (g (f (Fin.last k))) = 1) := by
            intro h
            apply hg
            intro i
            have hi := h i
            have hm0 : (α i).1 (g 0) ≤ (α i).1 (g (f 0)) :=
              (α i).1.monotone (g.monotone (Fin.zero_le _))
            have hm1 : (α i).1 (g (f (Fin.last k))) ≤ (α i).1 (g (Fin.last m)) :=
              (α i).1.monotone (g.monotone (Fin.le_last _))
            rw [hi.1] at hm0
            rw [hi.2] at hm1
            exact ⟨Fin.le_zero_iff.mp hm0, le_antisymm (Fin.le_last _) hm1⟩
          exact dif_neg hfg
  map_pt _ := rfl

/-- The coordinate-permutation action of $\Sigma_n$ on $S^n = (S^1)^{\wedge n}$. -/
def sphereAct (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    PointedSSetMap (sphereSSet n) (sphereSSet n) where
  toFun _ := fun
    | none => none
    | some α => some (fun i => α (σ⁻¹ i))
  map_pt _ := rfl
  map_sim {m l} f p := by
    cases p with
    | none => rfl
    | some α =>
        dsimp only [sphereSSet]
        by_cases h : ∀ i : Fin n,
            (α i).1 (f 0) = 0 ∧ (α i).1 (f (Fin.last m)) = 1
        · have hσ : ∀ i : Fin n,
              (α (σ⁻¹ i)).1 (f 0) = 0 ∧ (α (σ⁻¹ i)).1 (f (Fin.last m)) = 1 :=
            fun i => h (σ⁻¹ i)
          rw [dif_pos h, dif_pos hσ]
        · have hσ : ¬ (∀ i : Fin n,
              (α (σ⁻¹ i)).1 (f 0) = 0 ∧ (α (σ⁻¹ i)).1 (f (Fin.last m)) = 1) := by
            intro h'
            apply h
            intro i
            simpa using h' (σ i)
          rw [dif_neg h, dif_neg hσ]

/-- Structure map $S^1 \wedge S^n \to S^{n+1}$ prepending the $S^1$ coordinate. -/
noncomputable def sphereStructMap (n : ℕ) :
    PointedSSetMap (smash circleSSet (sphereSSet n)) (sphereSSet (n + 1)) where
  toFun q := fun
    | none => none
    | some (⟨none, hx⟩, _) => False.elim (hx rfl)
    | some (_, ⟨none, hy⟩) => False.elim (hy rfl)
    | some (⟨some α₀, _⟩, ⟨some α, _⟩) => some (Fin.cons (α := fun _ => NonConstTwo q) α₀ α)
  map_pt _ := rfl
  map_sim {m l} f p := by
    cases p with
    | none => rfl
    | some xy =>
        rcases xy with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        cases x with
        | none => exact False.elim (hx rfl)
        | some α₀ =>
          cases y with
          | none => exact False.elim (hy rfl)
          | some α =>
            dsimp only [smash, circleSSet, sphereSSet]
            by_cases h0 : α₀.1 (f 0) = 0 ∧ α₀.1 (f (Fin.last m)) = 1
            · by_cases hα : ∀ i : Fin n,
                  (α i).1 (f 0) = 0 ∧ (α i).1 (f (Fin.last m)) = 1
              · have hc : ∀ i : Fin (n + 1),
                    (Fin.cons (α := fun _ => NonConstTwo l) α₀ α i).1 (f 0) = 0 ∧
                    (Fin.cons (α := fun _ => NonConstTwo l) α₀ α i).1 (f (Fin.last m)) = 1 :=
                  Fin.cases h0 hα
                simp only [h0, hα, hc, and_self, implies_true, ↓reduceDIte, Option.some_ne_none]
                congr 1
                funext i
                refine Fin.cases rfl (fun _ => rfl) i
              · have hc : ¬ (∀ i : Fin (n + 1),
                    (Fin.cons (α := fun _ => NonConstTwo l) α₀ α i).1 (f 0) = 0 ∧
                    (Fin.cons (α := fun _ => NonConstTwo l) α₀ α i).1 (f (Fin.last m)) = 1) := by
                  intro hc'
                  exact hα (fun i => hc' i.succ)
                simp only [h0, hα, hc, and_self, ↓reduceDIte, Option.some_ne_none]
            · have hc : ¬ (∀ i : Fin (n + 1),
                  (Fin.cons (α := fun _ => NonConstTwo l) α₀ α i).1 (f 0) = 0 ∧
                  (Fin.cons (α := fun _ => NonConstTwo l) α₀ α i).1 (f (Fin.last m)) = 1) := by
                intro hc'
                exact h0 (hc' 0)
              simp only [h0, hc, ↓reduceDIte]

/-- Reduced $A$-linearization $\tilde{A}(X)$ of a pointed simplicial set $X$. -/
noncomputable def reducedLin (A : Type) [AddCommGroup A] (X : PointedSSet) : PointedSSet where
  simplex q := { c : X.simplex q →₀ A // c (X.pt q) = 0 }
  pt _ := ⟨0, rfl⟩
  map {m n} f c := ⟨(Finsupp.mapDomain (X.map f) c.1).erase (X.pt m), Finsupp.erase_same⟩
  map_id {n} c := by
    apply Subtype.ext
    dsimp only
    have hid : X.map (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = id := funext X.map_id
    rw [hid, Finsupp.mapDomain_id]
    ext x
    by_cases hx : x = X.pt n
    · subst hx; rw [Finsupp.erase_same, c.2]
    · rw [Finsupp.erase_ne hx]
  map_comp {k m n} f g c := by
    apply Subtype.ext
    dsimp only
    ext x
    by_cases hx : x = X.pt k
    · subst hx; simp only [Finsupp.erase_same]
    · rw [Finsupp.erase_ne hx, Finsupp.erase_ne hx]
      have hcomp : X.map (g.comp f) = (X.map f) ∘ (X.map g) := funext (X.map_comp f g)
      rw [hcomp, Finsupp.mapDomain_comp]
      have hsplit : Finsupp.mapDomain (X.map g) c.1 =
          (Finsupp.mapDomain (X.map g) c.1).erase (X.pt m) +
          Finsupp.single (X.pt m) (Finsupp.mapDomain (X.map g) c.1 (X.pt m)) := by
        ext y
        by_cases hy : y = X.pt m
        · subst hy; simp
        · rw [Finsupp.add_apply, Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy, add_zero]
      conv_lhs => rw [hsplit]
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, X.map_pt, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hx, add_zero]
  map_pt _ := by
    apply Subtype.ext
    simp only [Finsupp.mapDomain_zero, Finsupp.erase_zero]

/-- Functorial action of reduced $A$-linearization on morphisms. -/
noncomputable def reducedLinMap (A : Type) [AddCommGroup A] {X Y : PointedSSet}
    (φ : PointedSSetMap X Y) : PointedSSetMap (reducedLin A X) (reducedLin A Y) where
  toFun q c := ⟨(Finsupp.mapDomain (φ.toFun q) c.1).erase (Y.pt q), Finsupp.erase_same⟩
  map_pt _ := by
    apply Subtype.ext
    simp only [reducedLin, Finsupp.mapDomain_zero, Finsupp.erase_zero]
  map_sim {m n} f c := by
    apply Subtype.ext
    dsimp only [reducedLin]
    ext y
    by_cases hy : y = Y.pt m
    · subst hy; simp only [Finsupp.erase_same]
    · rw [Finsupp.erase_ne hy, Finsupp.erase_ne hy]
      let c0 : X.simplex n →₀ A := c.1
      have h1 : Finsupp.mapDomain (X.map f) c0 =
          (Finsupp.mapDomain (X.map f) c0).erase (X.pt m) +
          Finsupp.single (X.pt m) (Finsupp.mapDomain (X.map f) c0 (X.pt m)) := by
        ext z
        by_cases hz : z = X.pt m
        · subst hz; simp
        · rw [Finsupp.add_apply, Finsupp.erase_ne hz, Finsupp.single_eq_of_ne hz, add_zero]
      have h2 : Finsupp.mapDomain (φ.toFun n) c0 =
          (Finsupp.mapDomain (φ.toFun n) c0).erase (Y.pt n) +
          Finsupp.single (Y.pt n) (Finsupp.mapDomain (φ.toFun n) c0 (Y.pt n)) := by
        ext z
        by_cases hz : z = Y.pt n
        · subst hz; simp
        · rw [Finsupp.add_apply, Finsupp.erase_ne hz, Finsupp.single_eq_of_ne hz, add_zero]
      have hcomp : (φ.toFun m) ∘ (X.map f) = (Y.map f) ∘ (φ.toFun n) :=
        funext (φ.map_sim f)
      have heq : (Finsupp.mapDomain (φ.toFun m) (Finsupp.mapDomain (X.map f) c0)) y =
          (Finsupp.mapDomain (Y.map f) (Finsupp.mapDomain (φ.toFun n) c0)) y := by
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, hcomp]
      rw [h1, Finsupp.mapDomain_add, Finsupp.mapDomain_single, φ.map_pt, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hy, add_zero] at heq
      rw [h2, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Y.map_pt, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hy, add_zero] at heq
      exact heq

/-- Canonical assembly map $S^1 \wedge \tilde{A}(X) \to \tilde{A}(S^1 \wedge X)$. -/
noncomputable def smashReducedLinAssembly (A : Type) [AddCommGroup A] (X : PointedSSet) :
    PointedSSetMap (smash circleSSet (reducedLin A X)) (reducedLin A (smash circleSSet X)) where
  toFun q := fun
    | none => ⟨0, rfl⟩
    | some (⟨s, hs⟩, ⟨c, _⟩) =>
        ⟨(Finsupp.mapDomain
            (fun x : X.simplex q =>
              open Classical in
              if hx : x = X.pt q then none
              else some (⟨s, hs⟩, ⟨x, hx⟩))
            c.1).erase none,
          Finsupp.erase_same⟩
  map_pt _ := rfl
  map_sim {m n} f p := by
    cases p with
    | none =>
        apply Subtype.ext
        change (0 : (smash circleSSet X).simplex m →₀ A) =
          (Finsupp.mapDomain ((smash circleSSet X).map f) (0 : (smash circleSSet X).simplex n →₀ A)).erase
            ((smash circleSSet X).pt m)
        rw [Finsupp.mapDomain_zero, Finsupp.erase_zero]
    | some sc =>
        rcases sc with ⟨⟨s, hs⟩, ⟨c, hc⟩⟩
        apply Subtype.ext
        ext z
        by_cases hz : z = (smash circleSSet X).pt m
        · subst hz
          let lhs : (reducedLin A (smash circleSSet X)).simplex m :=
            match (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) with
            | none => ⟨0, rfl⟩
            | some (⟨s₁, hs₁⟩, ⟨c₁, _⟩) =>
                ⟨(Finsupp.mapDomain
                    (fun x : X.simplex m =>
                      open Classical in
                      if hx : x = X.pt m then (smash circleSSet X).pt m
                      else some (⟨s₁, hs₁⟩, ⟨x, hx⟩))
                    c₁.1).erase ((smash circleSSet X).pt m),
                  Finsupp.erase_same⟩
          change lhs.1 ((smash circleSSet X).pt m) =
            ((Finsupp.mapDomain ((smash circleSSet X).map f) _).erase ((smash circleSSet X).pt m))
              ((smash circleSSet X).pt m)
          rw [lhs.2, Finsupp.erase_same]
        · let φn : X.simplex n → (smash circleSSet X).simplex n := fun x =>
            open Classical in
            if hx : x = X.pt n then (smash circleSSet X).pt n else some (⟨s, hs⟩, ⟨x, hx⟩)
          let c0 : X.simplex n →₀ A := c.1
          have hsplit1 :
              Finsupp.mapDomain φn c0 =
              (Finsupp.mapDomain φn c0).erase ((smash circleSSet X).pt n) +
              Finsupp.single ((smash circleSSet X).pt n)
                (Finsupp.mapDomain φn c0 ((smash circleSSet X).pt n)) := by
            ext u
            by_cases hu : u = (smash circleSSet X).pt n
            · subst hu; simp
            · rw [Finsupp.add_apply, Finsupp.erase_ne hu, Finsupp.single_eq_of_ne hu, add_zero]
          by_cases hsm : circleSSet.map f s = circleSSet.pt m
          · have hsmash_none :
                (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) = none := by
              open Classical in
              change (if hx : circleSSet.map f s = circleSSet.pt m then none else _) = none
              exact dif_pos hsm
            change (match (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) with
                | none => (⟨0, rfl⟩ : (reducedLin A (smash circleSSet X)).simplex m)
                | some (⟨s₁, hs₁⟩, ⟨c₁, _⟩) =>
                    ⟨(Finsupp.mapDomain
                        (fun x : X.simplex m =>
                          open Classical in
                          if hx : x = X.pt m then (smash circleSSet X).pt m
                          else some (⟨s₁, hs₁⟩, ⟨x, hx⟩))
                        c₁.1).erase ((smash circleSSet X).pt m),
                      Finsupp.erase_same⟩).1 z =
              ((Finsupp.mapDomain ((smash circleSSet X).map f)
                ((Finsupp.mapDomain φn c0).erase ((smash circleSSet X).pt n))).erase
                ((smash circleSSet X).pt m)) z
            rw [hsmash_none, Finsupp.erase_ne hz]
            dsimp only
            rw [Finsupp.zero_apply]
            have hcomp0 : ((smash circleSSet X).map f) ∘ φn = fun _ => (smash circleSSet X).pt m := by
              funext x
              simp only [Function.comp_apply, φn]
              by_cases hx : x = X.pt n
              · subst hx; simp [smash]
              · simp only [hx, ↓reduceDIte, smash, hsm]
            have h0 :
                Finsupp.mapDomain ((smash circleSSet X).map f) (Finsupp.mapDomain φn c0) z = 0 := by
              rw [← Finsupp.mapDomain_comp, hcomp0, Finsupp.mapDomain, Finsupp.sum_apply]
              exact Finset.sum_eq_zero (fun _ _ => Finsupp.single_eq_of_ne hz)
            rw [hsplit1, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
                (smash circleSSet X).map_pt, Finsupp.add_apply,
                Finsupp.single_eq_of_ne hz, add_zero] at h0
            exact h0.symm
          · let φm : X.simplex m → (smash circleSSet X).simplex m := fun x =>
              open Classical in
              if hx : x = X.pt m then (smash circleSSet X).pt m
              else some (⟨circleSSet.map f s, hsm⟩, ⟨x, hx⟩)
            have hmap_eq :
                (Finsupp.mapDomain ((smash circleSSet X).map f)
                  ((Finsupp.mapDomain φn c0).erase ((smash circleSSet X).pt n))) z =
                (Finsupp.mapDomain φm
                  ((Finsupp.mapDomain (X.map f) c0).erase (X.pt m))) z := by
              have hsplit2 :
                  Finsupp.mapDomain (X.map f) c0 =
                  (Finsupp.mapDomain (X.map f) c0).erase (X.pt m) +
                  Finsupp.single (X.pt m) (Finsupp.mapDomain (X.map f) c0 (X.pt m)) := by
                ext u
                by_cases hu : u = X.pt m
                · subst hu; simp
                · rw [Finsupp.add_apply, Finsupp.erase_ne hu, Finsupp.single_eq_of_ne hu, add_zero]
              have hcomp : ((smash circleSSet X).map f) ∘ φn = φm ∘ (X.map f) := by
                funext x
                simp only [Function.comp_apply, φn, φm]
                by_cases hx : x = X.pt n
                · subst hx; simp [smash, X.map_pt]
                · simp only [hx, ↓reduceDIte, smash, hsm]
              have heq :
                  Finsupp.mapDomain ((smash circleSSet X).map f) (Finsupp.mapDomain φn c0) z =
                  Finsupp.mapDomain φm (Finsupp.mapDomain (X.map f) c0) z := by
                rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, hcomp]
              rw [hsplit1, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
                  (smash circleSSet X).map_pt, Finsupp.add_apply,
                  Finsupp.single_eq_of_ne hz, add_zero] at heq
              rw [hsplit2, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
                  show φm (X.pt m) = (smash circleSSet X).pt m from dif_pos rfl,
                  Finsupp.add_apply, Finsupp.single_eq_of_ne hz, add_zero] at heq
              exact heq
            by_cases hcm : (reducedLin A X).map f c = (reducedLin A X).pt m
            · have hsmash_none :
                  (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) = none := by
                open Classical in
                change (if hx : circleSSet.map f s = circleSSet.pt m then none
                  else if hy : (reducedLin A X).map f c = (reducedLin A X).pt m then none else _) = none
                rw [dif_neg hsm, dif_pos hcm]
              change (match (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) with
                  | none => (⟨0, rfl⟩ : (reducedLin A (smash circleSSet X)).simplex m)
                  | some (⟨s₁, hs₁⟩, ⟨c₁, _⟩) =>
                      ⟨(Finsupp.mapDomain
                          (fun x : X.simplex m =>
                            open Classical in
                            if hx : x = X.pt m then (smash circleSSet X).pt m
                            else some (⟨s₁, hs₁⟩, ⟨x, hx⟩))
                          c₁.1).erase ((smash circleSSet X).pt m),
                        Finsupp.erase_same⟩).1 z =
                ((Finsupp.mapDomain ((smash circleSSet X).map f)
                  ((Finsupp.mapDomain φn c0).erase ((smash circleSSet X).pt n))).erase
                  ((smash circleSSet X).pt m)) z
              rw [hsmash_none, Finsupp.erase_ne hz]
              dsimp only
              have hcm0 : (Finsupp.mapDomain (X.map f) c0).erase (X.pt m) = 0 :=
                congrArg Subtype.val hcm
              rw [hmap_eq, hcm0, Finsupp.mapDomain_zero, Finsupp.zero_apply]
            · have hsmash_some :
                  (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) =
                  some (⟨circleSSet.map f s, hsm⟩, ⟨(reducedLin A X).map f c, hcm⟩) := by
                open Classical in
                change (if hx : circleSSet.map f s = circleSSet.pt m then none
                  else if hy : (reducedLin A X).map f c = (reducedLin A X).pt m then none
                  else (some (⟨circleSSet.map f s, hx⟩, ⟨(reducedLin A X).map f c, hy⟩) :
                    (smash circleSSet (reducedLin A X)).simplex m)) = _
                rw [dif_neg hsm, dif_neg hcm]
              change (match (smash circleSSet (reducedLin A X)).map f (some (⟨s, hs⟩, ⟨c, hc⟩)) with
                  | none => (⟨0, rfl⟩ : (reducedLin A (smash circleSSet X)).simplex m)
                  | some (⟨s₁, hs₁⟩, ⟨c₁, _⟩) =>
                      ⟨(Finsupp.mapDomain
                          (fun x : X.simplex m =>
                            open Classical in
                            if hx : x = X.pt m then (smash circleSSet X).pt m
                            else some (⟨s₁, hs₁⟩, ⟨x, hx⟩))
                          c₁.1).erase ((smash circleSSet X).pt m),
                        Finsupp.erase_same⟩).1 z =
                ((Finsupp.mapDomain ((smash circleSSet X).map f)
                  ((Finsupp.mapDomain φn c0).erase ((smash circleSSet X).pt n))).erase
                  ((smash circleSSet X).pt m)) z
              rw [hsmash_some]
              dsimp only
              rw [Finsupp.erase_ne hz, Finsupp.erase_ne hz]
              exact hmap_eq.symm

/-- The Hurewicz map $h_X : X \to \tilde{\mathbb{Z}}(X)$ sending $x \mapsto 1 \cdot x$. -/
noncomputable def hurewiczMap (X : PointedSSet) : PointedSSetMap X (reducedLin ℤ X) where
  toFun q x := ⟨(Finsupp.single x (1 : ℤ)).erase (X.pt q), Finsupp.erase_same⟩
  map_pt q := by
    apply Subtype.ext
    simp only [reducedLin, Finsupp.erase_single]
  map_sim {m n} f x := by
    apply Subtype.ext
    dsimp only [reducedLin]
    ext y
    by_cases hy : y = X.pt m
    · subst hy; simp only [Finsupp.erase_same]
    · rw [Finsupp.erase_ne hy, Finsupp.erase_ne hy]
      by_cases hx : x = X.pt n
      · subst hx
        rw [X.map_pt, Finsupp.erase_single, Finsupp.mapDomain_zero, Finsupp.zero_apply,
            Finsupp.single_eq_of_ne hy]
      · have he : (Finsupp.single x (1 : ℤ)).erase (X.pt n) = Finsupp.single x 1 := by
          ext z
          by_cases hz : z = X.pt n
          · subst hz; rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (Ne.symm hx)]
          · rw [Finsupp.erase_ne hz]
        rw [he, Finsupp.mapDomain_single]

/-- A symmetric spectrum of pointed simplicial sets. -/
structure SymSpectrum where
  level : ℕ → PointedSSet
  act : ∀ n, Equiv.Perm (Fin n) → PointedSSetMap (level n) (level n)
  act_one : ∀ n q x, (act n 1).toFun q x = x
  act_mul : ∀ n σ τ q x, (act n (σ * τ)).toFun q x = (act n σ).toFun q ((act n τ).toFun q x)
  structMap : ∀ n, PointedSSetMap (smash circleSSet (level n)) (level (n + 1))

/-- A strict morphism of symmetric spectra. -/
structure SymSpectrumMap (E F : SymSpectrum) where
  levelMap : ∀ n, PointedSSetMap (E.level n) (F.level n)
  equivariant : ∀ n (σ : Equiv.Perm (Fin n)) q x,
    (levelMap n).toFun q ((E.act n σ).toFun q x) = (F.act n σ).toFun q ((levelMap n).toFun q x)
  comm_struct : ∀ n q (p : (smash circleSSet (E.level n)).simplex q),
    (levelMap (n + 1)).toFun q ((E.structMap n).toFun q p) =
      (F.structMap n).toFun q
        (match p with
        | none => none
        | some (s, ⟨x, _⟩) =>
            open Classical in
            if hx : (levelMap n).toFun q x = (F.level n).pt q then none
            else some (s, ⟨(levelMap n).toFun q x, hx⟩))

/-- The sphere symmetric spectrum $\mathbb{S}$. -/
noncomputable def sphereSpectrum : SymSpectrum where
  level := sphereSSet
  act := sphereAct
  act_one n q p := by
    cases p <;> rfl
  act_mul n σ τ q p := by
    cases p with
    | none => rfl
    | some α => rfl
  structMap := sphereStructMap

/-- The explicit Eilenberg-MacLane symmetric spectrum $HA = \tilde{A}(\mathbb{S})$. -/
noncomputable def eilenbergMacLane (A : Type) [AddCommGroup A] : SymSpectrum where
  level n := reducedLin A (sphereSSet n)
  act n σ := reducedLinMap A (sphereAct n σ)
  act_one n q c := by
    apply Subtype.ext
    dsimp only [reducedLinMap, reducedLin]
    have hid : (sphereAct n 1).toFun q = id := by
      funext p; cases p <;> rfl
    rw [hid, Finsupp.mapDomain_id]
    ext p
    by_cases hp : p = (sphereSSet n).pt q
    · subst hp; rw [Finsupp.erase_same, c.2]
    · rw [Finsupp.erase_ne hp]
  act_mul n σ τ q c := by
    apply Subtype.ext
    dsimp only [reducedLinMap, reducedLin]
    ext p
    by_cases hp : p = (sphereSSet n).pt q
    · subst hp; rw [Finsupp.erase_same, Finsupp.erase_same]
    · rw [Finsupp.erase_ne hp, Finsupp.erase_ne hp]
      let c0 : (sphereSSet n).simplex q →₀ A := c.1
      have hsplit : Finsupp.mapDomain ((sphereAct n τ).toFun q) c0 =
          (Finsupp.mapDomain ((sphereAct n τ).toFun q) c0).erase ((sphereSSet n).pt q) +
          Finsupp.single ((sphereSSet n).pt q)
            (Finsupp.mapDomain ((sphereAct n τ).toFun q) c0 ((sphereSSet n).pt q)) := by
        ext u
        by_cases hu : u = (sphereSSet n).pt q
        · subst hu; simp
        · rw [Finsupp.add_apply, Finsupp.erase_ne hu, Finsupp.single_eq_of_ne hu, add_zero]
      have hcomp : ((sphereAct n (σ * τ)).toFun q) =
          ((sphereAct n σ).toFun q) ∘ ((sphereAct n τ).toFun q) := by
        funext u; cases u <;> rfl
      rw [hcomp, Finsupp.mapDomain_comp]
      conv_lhs => rw [hsplit]
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, (sphereAct n σ).map_pt,
          Finsupp.add_apply, Finsupp.single_eq_of_ne hp, add_zero]
  structMap n :=
    (reducedLinMap A (sphereStructMap n)).comp (smashReducedLinAssembly A (sphereSSet n))

/-- The strict Hurewicz morphism $h : \mathbb{S} \to H\mathbb{Z}$. -/
noncomputable def hurewiczSpectrumMap : SymSpectrumMap sphereSpectrum (eilenbergMacLane ℤ) where
  levelMap n := hurewiczMap (sphereSSet n)
  equivariant n σ q p := by
    let p0 : (sphereSSet n).simplex q := p
    apply Subtype.ext
    dsimp only [hurewiczMap, eilenbergMacLane, reducedLinMap, sphereSpectrum]
    ext u
    by_cases hu : u = (sphereSSet n).pt q
    · subst hu; rw [Finsupp.erase_same, Finsupp.erase_same]
    · rw [Finsupp.erase_ne hu, Finsupp.erase_ne hu]
      by_cases hp : p0 = (sphereSSet n).pt q
      · change (Finsupp.single ((sphereAct n σ).toFun q p0) (1 : ℤ)) u =
          (Finsupp.mapDomain ((sphereAct n σ).toFun q)
            ((Finsupp.single p0 (1 : ℤ)).erase ((sphereSSet n).pt q))) u
        rw [hp, (sphereAct n σ).map_pt, Finsupp.erase_single, Finsupp.mapDomain_zero,
            Finsupp.zero_apply, Finsupp.single_eq_of_ne hu]
      · have he : (Finsupp.single p0 (1 : ℤ)).erase ((sphereSSet n).pt q) = Finsupp.single p0 1 := by
          ext v
          by_cases hv : v = (sphereSSet n).pt q
          · subst hv; rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (Ne.symm hp)]
          · rw [Finsupp.erase_ne hv]
        change (Finsupp.single ((sphereAct n σ).toFun q p0) (1 : ℤ)) u =
          (Finsupp.mapDomain ((sphereAct n σ).toFun q)
            ((Finsupp.single p0 (1 : ℤ)).erase ((sphereSSet n).pt q))) u
        rw [he, Finsupp.mapDomain_single]
  comm_struct n q p := by
    dsimp only [sphereSpectrum] at p ⊢
    cases p with
    | none =>
        apply Subtype.ext
        dsimp only [sphereSpectrum, eilenbergMacLane, hurewiczMap, PointedSSetMap.comp,
          smashReducedLinAssembly, reducedLinMap, sphereStructMap]
        rw [show (none : (sphereSSet (n + 1)).simplex q) = (sphereSSet (n + 1)).pt q from rfl,
            Finsupp.erase_single, Finsupp.mapDomain_zero, Finsupp.erase_zero]
    | some sx =>
        rcases sx with ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
        have hne : (hurewiczMap (sphereSSet n)).toFun q x ≠ (reducedLin ℤ (sphereSSet n)).pt q := by
          intro h0
          have hv := congrArg (fun c => c.1 x) h0
          dsimp only [hurewiczMap, reducedLin] at hv
          rw [Finsupp.erase_ne hx, Finsupp.single_eq_same, Finsupp.zero_apply] at hv
          exact one_ne_zero hv
        dsimp only [eilenbergMacLane]
        have harg :
            (open Classical in
              if hx' : (hurewiczMap (sphereSSet n)).toFun q x = (reducedLin ℤ (sphereSSet n)).pt q
              then (none : (smash circleSSet (reducedLin ℤ (sphereSSet n))).simplex q)
              else some (⟨s, hs⟩, ⟨(hurewiczMap (sphereSSet n)).toFun q x, hx'⟩)) =
            some (⟨s, hs⟩, ⟨(hurewiczMap (sphereSSet n)).toFun q x, hne⟩) := dif_neg hne
        refine Eq.trans ?_ (congrArg (((reducedLinMap ℤ (sphereStructMap n)).comp
          (smashReducedLinAssembly ℤ (sphereSSet n))).toFun q) harg.symm)
        apply Subtype.ext
        dsimp only [hurewiczMap, PointedSSetMap.comp, reducedLinMap, smashReducedLinAssembly]
        ext u
        by_cases hu : u = (sphereSSet (n + 1)).pt q
        · subst hu; rw [Finsupp.erase_same, Finsupp.erase_same]
        · rw [Finsupp.erase_ne hu, Finsupp.erase_ne hu]
          have he : (Finsupp.single x (1 : ℤ)).erase ((sphereSSet n).pt q) = Finsupp.single x 1 := by
            ext v
            by_cases hv : v = (sphereSSet n).pt q
            · subst hv; rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (Ne.symm hx)]
            · rw [Finsupp.erase_ne hv]
          rw [he, Finsupp.mapDomain_single, dif_neg hx]
          let p' : (smash circleSSet (sphereSSet n)).simplex q := some (⟨s, hs⟩, ⟨x, hx⟩)
          have hne2 : p' ≠ (smash circleSSet (sphereSSet n)).pt q := Option.some_ne_none _
          have he2 : (Finsupp.single p' (1 : ℤ)).erase ((smash circleSSet (sphereSSet n)).pt q) =
              Finsupp.single p' 1 := by
            ext v
            by_cases hv : v = (smash circleSSet (sphereSSet n)).pt q
            · subst hv; rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (Ne.symm hne2)]
            · rw [Finsupp.erase_ne hv]
          change (Finsupp.single ((sphereStructMap n).toFun q p') (1 : ℤ)) u =
            (Finsupp.mapDomain ((sphereStructMap n).toFun q)
              ((Finsupp.single p' (1 : ℤ)).erase ((smash circleSSet (sphereSSet n)).pt q))) u
          rw [he2, Finsupp.mapDomain_single]

/-! ### 2. Reduced simplicial chains, degree-2 homology of $S^2$, and the $\Sigma_2$ obstruction -/

/-- Coface order homomorphism $\delta_i : \mathrm{Fin}(q+1) \to_o \mathrm{Fin}(q+2)$. -/
def cofaceHom {q : ℕ} (i : Fin (q + 2)) : Fin (q + 1) →o Fin (q + 2) :=
  ⟨i.succAbove, (Fin.strictMono_succAbove i).monotone⟩

/-- Reduced $q$-chain subgroup $\tilde{C}_q(X; \mathbb{Z}) \le (X_q \to_0 \mathbb{Z})$. -/
noncomputable def reducedChainSubgroup (X : PointedSSet) (q : ℕ) :
    AddSubgroup (X.simplex q →₀ ℤ) where
  carrier := { c | c (X.pt q) = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a (X.pt q) = 0 at ha
    change b (X.pt q) = 0 at hb
    change (a + b) (X.pt q) = 0
    rw [Finsupp.add_apply, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change a (X.pt q) = 0 at ha
    change (-a) (X.pt q) = 0
    rw [Finsupp.neg_apply, ha, neg_zero]

/-- Reduced $q$-chain group $\tilde{C}_q(X; \mathbb{Z})$. -/
noncomputable abbrev ReducedChain (X : PointedSSet) (q : ℕ) : Type :=
  reducedChainSubgroup X q

/-- Scale a `ℤ`-valued `Finsupp` by `k : ℤ` via `mapRange`. -/
noncomputable def scaleFinsupp {α : Type} (k : ℤ) (c : α →₀ ℤ) : α →₀ ℤ :=
  c.mapRange (fun a => k * a) (mul_zero k)

/-- Reduced boundary map $\partial_{q+1} : \tilde{C}_{q+1}(X) \to \tilde{C}_q(X)$. -/
noncomputable def reducedBoundary (X : PointedSSet) (q : ℕ) :
    ReducedChain X (q + 1) →+ ReducedChain X q where
  toFun c :=
    ⟨Finset.univ.sum (fun i : Fin (q + 2) =>
        scaleFinsupp ((-1 : ℤ) ^ i.val)
          ((Finsupp.mapDomain (X.map (cofaceHom i)) c.1).erase (X.pt q))),
      by
        change (Finset.univ.sum (fun i : Fin (q + 2) =>
          scaleFinsupp ((-1 : ℤ) ^ i.val)
            ((Finsupp.mapDomain (X.map (cofaceHom i)) c.1).erase (X.pt q)))) (X.pt q) = 0
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero (fun i _ => by
          simp [scaleFinsupp, Finsupp.erase_same])⟩
  map_zero' := by
    apply Subtype.ext
    change Finset.univ.sum (fun i : Fin (q + 2) =>
      scaleFinsupp ((-1 : ℤ) ^ i.val)
        ((Finsupp.mapDomain (X.map (cofaceHom i)) (0 : X.simplex (q + 1) →₀ ℤ)).erase (X.pt q))) = 0
    exact Finset.sum_eq_zero (fun i _ => by
      ext y; simp [scaleFinsupp, Finsupp.mapDomain_zero])
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext y
    change (Finset.univ.sum (fun i : Fin (q + 2) =>
      scaleFinsupp ((-1 : ℤ) ^ i.val)
        ((Finsupp.mapDomain (X.map (cofaceHom i)) (c₁.1 + c₂.1)).erase (X.pt q)))) y =
      (Finset.univ.sum (fun i : Fin (q + 2) =>
        scaleFinsupp ((-1 : ℤ) ^ i.val)
          ((Finsupp.mapDomain (X.map (cofaceHom i)) c₁.1).erase (X.pt q))) +
       Finset.univ.sum (fun i : Fin (q + 2) =>
        scaleFinsupp ((-1 : ℤ) ^ i.val)
          ((Finsupp.mapDomain (X.map (cofaceHom i)) c₂.1).erase (X.pt q)))) y
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
        Finsupp.finsetSum_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [scaleFinsupp, Finsupp.mapRange_apply]
    by_cases hy : y = X.pt q
    · subst hy; simp [Finsupp.erase_same]
    · rw [Finsupp.erase_ne hy, Finsupp.erase_ne hy, Finsupp.erase_ne hy,
          Finsupp.mapDomain_add, Finsupp.add_apply, mul_add]

/-- Canonical chain map $f_\sharp : \tilde{C}_q(X) \to \tilde{C}_q(Y)$ induced by a pointed
simplicial map $f : X \to \tilde{\mathbb{Z}}(Y)$. -/
noncomputable def evalLinChainMap {X Y : PointedSSet}
    (f : PointedSSetMap X (reducedLin ℤ Y)) (q : ℕ) :
    ReducedChain X q →+ ReducedChain Y q where
  toFun c :=
    ⟨c.1.sum (fun x a => scaleFinsupp a (f.toFun q x).1),
      by
        change (c.1.sum (fun x a => scaleFinsupp a (f.toFun q x).1)) (Y.pt q) = 0
        rw [Finsupp.sum_apply]
        exact Finset.sum_eq_zero (fun x _ => by
          simp [scaleFinsupp, (f.toFun q x).2])⟩
  map_zero' := by
    apply Subtype.ext
    change (0 : X.simplex q →₀ ℤ).sum (fun x a => scaleFinsupp a (f.toFun q x).1) = 0
    exact Finsupp.sum_zero_index
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change (c₁.1 + c₂.1).sum (fun x a => scaleFinsupp a (f.toFun q x).1) =
      c₁.1.sum (fun x a => scaleFinsupp a (f.toFun q x).1) +
      c₂.1.sum (fun x a => scaleFinsupp a (f.toFun q x).1)
    exact Finsupp.sum_add_index'
      (fun x => by ext y; simp [scaleFinsupp])
      (fun x a b => by ext y; simp [scaleFinsupp, add_mul])

/-- The two non-constant monotone maps $\mathrm{Fin}\, 3 \to_o \mathrm{Fin}\, 2$. -/
def ncA : NonConstTwo 2 :=
  ⟨⟨fun i => if i.val = 0 then 0 else 1, by
      intro i j hij
      change (if i.val = 0 then (0 : Fin 2) else 1) ≤ if j.val = 0 then 0 else 1
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · simp [hi, hj]
        · simp [hi, hj]
      · by_cases hj : j.val = 0
        · exfalso; exact hi (Nat.eq_zero_of_le_zero (hj ▸ hij))
        · simp [hi, hj]⟩,
   ⟨rfl, rfl⟩⟩

def ncB : NonConstTwo 2 :=
  ⟨⟨fun i => if i.val ≤ 1 then 0 else 1, by
      intro i j hij
      change (if i.val ≤ 1 then (0 : Fin 2) else 1) ≤ if j.val ≤ 1 then 0 else 1
      by_cases hi : i.val ≤ 1
      · by_cases hj : j.val ≤ 1
        · simp [hi, hj]
        · simp [hi, hj]
      · by_cases hj : j.val ≤ 1
        · exfalso; exact hi (le_trans hij hj)
        · simp [hi, hj]⟩,
   ⟨rfl, rfl⟩⟩

/-- The two non-degenerate 2-simplices of $S^2 = S^1 \wedge S^1$. -/
def s2Upper : (sphereSSet 2).simplex 2 :=
  some (fun i : Fin 2 => if i.val = 0 then ncA else ncB)

def s2Lower : (sphereSSet 2).simplex 2 :=
  some (fun i : Fin 2 => if i.val = 0 then ncB else ncA)

/-- Fundamental 2-cycle $z_2 = \mathrm{upper} - \mathrm{lower} \in \tilde{C}_2(S^2; \mathbb{Z})$. -/
noncomputable def s2FundCycle : ReducedChain (sphereSSet 2) 2 :=
  ⟨Finsupp.single s2Upper (1 : ℤ) - Finsupp.single s2Lower 1, by
    change (Finsupp.single s2Upper (1 : ℤ) - Finsupp.single s2Lower (1 : ℤ)) ((sphereSSet 2).pt 2) = 0
    rw [Finsupp.sub_apply,
        Finsupp.single_eq_of_ne (show s2Upper ≠ (sphereSSet 2).pt 2 from Option.some_ne_none _).symm,
        Finsupp.single_eq_of_ne (show s2Lower ≠ (sphereSSet 2).pt 2 from Option.some_ne_none _).symm,
        sub_self]⟩

/-- Degree functional $\deg_2 : \tilde{C}_2(S^2; \mathbb{Z}) \to \mathbb{Z}$. -/
noncomputable def s2Deg : ReducedChain (sphereSSet 2) 2 →+ ℤ where
  toFun c := c.1 s2Upper
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The transposition $\tau = (0\;1) \in \Sigma_2$. -/
def swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- A symmetric spectrum whose level-2 space is $S^2$ with the trivial $\Sigma_2$-action. -/
def IsTrivialSwap2 (E : SymSpectrum) : Prop :=
  E.level 2 = sphereSSet 2 ∧
  ∀ q x, (E.act 2 swap2).toFun q x = x

/-! ### 3. Cofibrant naturality obstruction: $I, I^{\mathrm{op}} \hookrightarrow S^1_{(2)}$ -/

/-- The pointed simplicial interval $I = (\Delta^1, 0)$. -/
def interval0 : PointedSSet where
  simplex q := Fin (q + 1) →o Fin 2
  pt _ := OrderHom.const _ 0
  map f α := α.comp f
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_pt _ := rfl

/-- The opposite pointed simplicial interval $I^{\mathrm{op}} = (\Delta^1, 1)$. -/
def interval1 : PointedSSet where
  simplex q := Fin (q + 1) →o Fin 2
  pt _ := OrderHom.const _ 1
  map f α := α.comp f
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_pt _ := rfl

/-- Simplices of the pointed 2-gon circle $S^1_{(2)}$. -/
inductive TwoGonSimplex (q : ℕ) where
  | v0 : TwoGonSimplex q
  | v1 : TwoGonSimplex q
  | e0 : NonConstTwo q → TwoGonSimplex q
  | e1 : NonConstTwo q → TwoGonSimplex q

/-- The pointed 2-gon simplicial circle $S^1_{(2)}$. -/
def twoGon : PointedSSet where
  simplex := TwoGonSimplex
  pt _ := TwoGonSimplex.v0
  map {m n} f := fun
    | TwoGonSimplex.v0 => TwoGonSimplex.v0
    | TwoGonSimplex.v1 => TwoGonSimplex.v1
    | TwoGonSimplex.e0 ⟨α, _⟩ =>
        if h : α (f 0) = 0 ∧ α (f (Fin.last m)) = 1 then
          TwoGonSimplex.e0 ⟨α.comp f, h⟩
        else if α (f 0) = 0 then TwoGonSimplex.v0
        else TwoGonSimplex.v1
    | TwoGonSimplex.e1 ⟨α, _⟩ =>
        if h : α (f 0) = 0 ∧ α (f (Fin.last m)) = 1 then
          TwoGonSimplex.e1 ⟨α.comp f, h⟩
        else if α (f 0) = 0 then TwoGonSimplex.v1
        else TwoGonSimplex.v0
  map_id {n} x := by
    cases x with
    | v0 => rfl
    | v1 => rfl
    | e0 α => rcases α with ⟨α, hα⟩; exact dif_pos hα
    | e1 α => rcases α with ⟨α, hα⟩; exact dif_pos hα
  map_comp {k m n} f g x := by
    have hconst0 : ∀ (α : Fin (n + 1) →o Fin 2),
        ¬ (α (g 0) = 0 ∧ α (g (Fin.last m)) = 1) → α (g 0) = 0 →
        ∀ j : Fin (m + 1), α (g j) = 0 := by
      intro α hg hg0 j
      have hlast : α (g (Fin.last m)) = 0 := by
        rcases (fun (a : Fin 2) => show a = 0 ∨ a = 1 from match a with | 0 => Or.inl rfl | 1 => Or.inr rfl) (α (g (Fin.last m))) with h | h
        · exact h
        · exact False.elim (hg ⟨hg0, h⟩)
      have hle := α.monotone (g.monotone (Fin.le_last j))
      rw [hlast] at hle
      exact Fin.le_zero_iff.mp hle
    have hconst1 : ∀ (α : Fin (n + 1) →o Fin 2),
        α (g 0) ≠ 0 → ∀ j : Fin (m + 1), α (g j) = 1 := by
      intro α hg0 j
      have hg1 : α (g 0) = 1 := by
        rcases (fun (a : Fin 2) => show a = 0 ∨ a = 1 from match a with | 0 => Or.inl rfl | 1 => Or.inr rfl) (α (g 0)) with h | h
        · exact False.elim (hg0 h)
        · exact h
      have hge := α.monotone (g.monotone (Fin.zero_le j))
      rw [hg1] at hge
      exact le_antisymm (Fin.le_last _) hge
    cases x with
    | v0 => rfl
    | v1 => rfl
    | e0 α =>
        rcases α with ⟨α, _⟩
        dsimp only
        by_cases hg : α (g 0) = 0 ∧ α (g (Fin.last m)) = 1
        · rw [dif_pos hg]; rfl
        · by_cases hg0 : α (g 0) = 0
          · have hall := hconst0 α hg hg0
            simp only [hg0, ↓reduceDIte, ↓reduceIte, OrderHom.comp_coe, Function.comp_apply,
              hall, Fin.zero_ne_one, and_false]
          · have hall := hconst1 α hg0
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [OrderHom.comp_coe, Function.comp_apply, hall, h10, false_and,
              ↓reduceDIte, ↓reduceIte]
    | e1 α =>
        rcases α with ⟨α, _⟩
        dsimp only
        by_cases hg : α (g 0) = 0 ∧ α (g (Fin.last m)) = 1
        · rw [dif_pos hg]; rfl
        · by_cases hg0 : α (g 0) = 0
          · have hall := hconst0 α hg hg0
            simp only [hg0, ↓reduceDIte, ↓reduceIte, OrderHom.comp_coe, Function.comp_apply,
              hall, Fin.zero_ne_one, and_false]
          · have hall := hconst1 α hg0
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [OrderHom.comp_coe, Function.comp_apply, hall, h10, false_and,
              ↓reduceDIte, ↓reduceIte]
  map_pt _ := rfl

/-- Pointed simplicial inclusion $i_0 : I \hookrightarrow S^1_{(2)}$ onto edge $e_0$. -/
def incl0 : PointedSSetMap interval0 twoGon where
  toFun q (α : Fin (q + 1) →o Fin 2) :=
    if h : α 0 = 0 ∧ α (Fin.last q) = 1 then TwoGonSimplex.e0 ⟨α, h⟩
    else if α 0 = 0 then TwoGonSimplex.v0
    else TwoGonSimplex.v1
  map_pt q := by
    change (if h : (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then _ else if (0 : Fin 2) = 0 then _ else _) =
      TwoGonSimplex.v0
    simp
  map_sim {m n} f (α : Fin (n + 1) →o Fin 2) := by
    dsimp only [interval0, twoGon]
    by_cases h : α 0 = 0 ∧ α (Fin.last n) = 1
    · rw [dif_pos h]; rfl
    · by_cases h0 : α 0 = 0
      · have hall : ∀ j : Fin (n + 1), α j = 0 := by
          intro j
          have hlast : α (Fin.last n) = 0 := by
            rcases (fun (a : Fin 2) => show a = 0 ∨ a = 1 from match a with | 0 => Or.inl rfl | 1 => Or.inr rfl) (α (Fin.last n)) with hl | hl
            · exact hl
            · exact False.elim (h ⟨h0, hl⟩)
          have hle := α.monotone (Fin.le_last j)
          rw [hlast] at hle
          exact Fin.le_zero_iff.mp hle
        simp only [h0, ↓reduceDIte, ↓reduceIte, OrderHom.comp_coe, Function.comp_apply,
          hall, Fin.zero_ne_one, and_false]
      · have h1 : α 0 = 1 := by
          rcases (fun (a : Fin 2) => show a = 0 ∨ a = 1 from match a with | 0 => Or.inl rfl | 1 => Or.inr rfl) (α 0) with hl | hl
          · exact False.elim (h0 hl)
          · exact hl
        have hall : ∀ j : Fin (n + 1), α j = 1 := by
          intro j
          have hge := α.monotone (Fin.zero_le j)
          rw [h1] at hge
          exact le_antisymm (Fin.le_last _) hge
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [OrderHom.comp_coe, Function.comp_apply, hall, h10, false_and,
          ↓reduceDIte, ↓reduceIte]

/-- Pointed simplicial inclusion $i_1 : I^{\mathrm{op}} \hookrightarrow S^1_{(2)}$ onto edge $e_1$. -/
def incl1 : PointedSSetMap interval1 twoGon where
  toFun q (α : Fin (q + 1) →o Fin 2) :=
    if h : α 0 = 0 ∧ α (Fin.last q) = 1 then TwoGonSimplex.e1 ⟨α, h⟩
    else if α 0 = 0 then TwoGonSimplex.v1
    else TwoGonSimplex.v0
  map_pt q := by
    change (if h : (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then _ else if (1 : Fin 2) = 0 then _ else _) =
      TwoGonSimplex.v0
    simp
  map_sim {m n} f (α : Fin (n + 1) →o Fin 2) := by
    dsimp only [interval1, twoGon]
    by_cases h : α 0 = 0 ∧ α (Fin.last n) = 1
    · rw [dif_pos h]; rfl
    · by_cases h0 : α 0 = 0
      · have hall : ∀ j : Fin (n + 1), α j = 0 := by
          intro j
          have hlast : α (Fin.last n) = 0 := by
            rcases (fun (a : Fin 2) => show a = 0 ∨ a = 1 from match a with | 0 => Or.inl rfl | 1 => Or.inr rfl) (α (Fin.last n)) with hl | hl
            · exact hl
            · exact False.elim (h ⟨h0, hl⟩)
          have hle := α.monotone (Fin.le_last j)
          rw [hlast] at hle
          exact Fin.le_zero_iff.mp hle
        simp only [h0, ↓reduceDIte, ↓reduceIte, OrderHom.comp_coe, Function.comp_apply,
          hall, Fin.zero_ne_one, and_false]
      · have h1 : α 0 = 1 := by
          rcases (fun (a : Fin 2) => show a = 0 ∨ a = 1 from match a with | 0 => Or.inl rfl | 1 => Or.inr rfl) (α 0) with hl | hl
          · exact False.elim (h0 hl)
          · exact hl
        have hall : ∀ j : Fin (n + 1), α j = 1 := by
          intro j
          have hge := α.monotone (Fin.zero_le j)
          rw [h1] at hge
          exact le_antisymm (Fin.le_last _) hge
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [OrderHom.comp_coe, Function.comp_apply, hall, h10, false_and,
          ↓reduceDIte, ↓reduceIte]

/-- The unique non-constant monotone map $\mathrm{Fin}\, 2 \to_o \mathrm{Fin}\, 2$. -/
def nc1 : NonConstTwo 1 := ⟨OrderHom.id, ⟨rfl, rfl⟩⟩

/-- Fundamental 1-cycle $z_1 = e_0 + e_1 \in \tilde{C}_1(S^1_{(2)}; \mathbb{Z})$. -/
noncomputable def twoGonFundCycle : ReducedChain twoGon 1 :=
  ⟨Finsupp.single (TwoGonSimplex.e0 nc1) (1 : ℤ) +
    Finsupp.single (TwoGonSimplex.e1 nc1) (1 : ℤ), by
    change (Finsupp.single (TwoGonSimplex.e0 nc1) (1 : ℤ) +
            Finsupp.single (TwoGonSimplex.e1 nc1) (1 : ℤ)) TwoGonSimplex.v0 = 0
    have h0 : TwoGonSimplex.v0 ≠ TwoGonSimplex.e0 nc1 := by intro h; cases h
    have h1 : TwoGonSimplex.v0 ≠ TwoGonSimplex.e1 nc1 := by intro h; cases h
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1, add_zero]⟩

/-- Degree functional $\omega : \tilde{C}_1(S^1_{(2)}; \mathbb{Z}) \to \mathbb{Z}$. -/
noncomputable def twoGonDeg : ReducedChain twoGon 1 →+ ℤ where
  toFun c := c.1 (TwoGonSimplex.e0 nc1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-! ### 4. Positive functorial construction: $\mathbb{Z}$-graded chain complexes & $\tau_{\le 0}$ -/

/-- A $\mathbb{Z}$-graded chain complex of abelian groups with differential
$d_{i,j} : C_i \to C_j$ supported on $i = j + 1$ and satisfying $d_{j,k} \circ d_{i,j} = 0$. -/
structure ChainComplexZ where
  grp : ℤ → Type
  inst : ∀ n, AddCommGroup (grp n)
  d : ∀ i j : ℤ, grp i →+ grp j
  shape : ∀ i j, i ≠ j + 1 → d i j = 0
  d_comp : ∀ i j k x, d j k (d i j x) = 0

instance (C : ChainComplexZ) (n : ℤ) : AddCommGroup (C.grp n) := C.inst n

/-- A morphism of $\mathbb{Z}$-graded chain complexes. -/
structure ChainMap (C D : ChainComplexZ) where
  f : ∀ n, C.grp n →+ D.grp n
  comm : ∀ i j x, f j (C.d i j x) = D.d i j (f i x)

/-- Composition of chain maps. -/
def ChainMap.comp {C D E : ChainComplexZ} (g : ChainMap D E) (f : ChainMap C D) :
    ChainMap C E where
  f n := (g.f n).comp (f.f n)
  comm i j x := by simp only [AddMonoidHom.comp_apply, f.comm, g.comm]

/-- $n$-th homology group $H_n(C) = \ker(d_{n,n-1}) / \mathrm{im}(d_{n+1,n})$. -/
def Homology (C : ChainComplexZ) (n : ℤ) : Type :=
  (C.d n (n - 1)).ker ⧸ ((C.d (n + 1) n).range.comap (C.d n (n - 1)).ker.subtype)

instance (C : ChainComplexZ) (n : ℤ) : AddCommGroup (Homology C n) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Induced homomorphism on $n$-th homology $\varphi_* : H_n(C) \to H_n(D)$. -/
def inducedHomology {C D : ChainComplexZ} (φ : ChainMap C D) (n : ℤ) :
    Homology C n →+ Homology D n :=
  QuotientAddGroup.map
    ((C.d (n + 1) n).range.comap (C.d n (n - 1)).ker.subtype)
    ((D.d (n + 1) n).range.comap (D.d n (n - 1)).ker.subtype)
    { toFun := fun x => ⟨φ.f n x.1, by
        rw [AddMonoidHom.mem_ker, ← φ.comm n (n - 1) x.1, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩
      map_zero' := by apply Subtype.ext; exact map_zero (φ.f n)
      map_add' := fun x y => by apply Subtype.ext; exact map_add (φ.f n) x.1 y.1 }
    (by
      rintro ⟨x, hx⟩ hxmem
      rw [AddSubgroup.mem_comap] at hxmem ⊢
      rcases hxmem with ⟨y, hy⟩
      refine ⟨φ.f (n + 1) y, ?_⟩
      rw [← φ.comm (n + 1) n y, hy]
      rfl)

/-- Underlying graded abelian groups of the $0$-th Postnikov truncation $\tau_{\le 0} C$. -/
abbrev postnikov0Grp (C : ChainComplexZ) : ℤ → Type
  | Int.ofNat 0 => C.grp 0 ⧸ (C.d 1 0).range
  | Int.ofNat (_ + 1) => PUnit
  | Int.negSucc k => C.grp (Int.negSucc k)

instance (C : ChainComplexZ) : ∀ n, AddCommGroup (postnikov0Grp C n)
  | Int.ofNat 0 => QuotientAddGroup.Quotient.addCommGroup _
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc k => C.inst (Int.negSucc k)

/-- The induced differential $\bar{d}_0 : C_0 / \mathrm{im}(d_1) \to C_{-1}$. -/
def postnikov0D0 (C : ChainComplexZ) :
    C.grp 0 ⧸ (C.d 1 0).range →+ C.grp (Int.negSucc 0) :=
  QuotientAddGroup.lift (C.d 1 0).range (C.d 0 (Int.negSucc 0)) (by
    rintro x ⟨y, rfl⟩
    exact C.d_comp 1 0 (Int.negSucc 0) y)

/-- The canonical $0$-th Postnikov truncation $\tau_{\le 0} C$. -/
def postnikov0 (C : ChainComplexZ) : ChainComplexZ where
  grp := postnikov0Grp C
  inst _ := inferInstance
  d
    | Int.ofNat 0, Int.negSucc 0 => postnikov0D0 C
    | Int.negSucc i, Int.negSucc j => C.d (Int.negSucc i) (Int.negSucc j)
    | _, _ => 0
  shape
    | Int.ofNat 0, Int.negSucc 0, h => False.elim (h rfl)
    | Int.negSucc i, Int.negSucc j, h => C.shape (Int.negSucc i) (Int.negSucc j) h
    | Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, Int.ofNat _, _ => rfl
  d_comp
    | Int.ofNat 0, Int.negSucc 0, Int.negSucc k, x => by
        refine QuotientAddGroup.induction_on x (fun c => ?_)
        change C.d (Int.negSucc 0) (Int.negSucc k) (postnikov0D0 C (QuotientAddGroup.mk c)) = 0
        rw [postnikov0D0, QuotientAddGroup.lift_mk]
        exact C.d_comp 0 (Int.negSucc 0) (Int.negSucc k) c
    | Int.ofNat 0, Int.negSucc 0, Int.ofNat _, _ => rfl
    | Int.ofNat 0, Int.ofNat _, _, _ => map_zero _
    | Int.ofNat 0, Int.negSucc (_ + 1), _, _ => map_zero _
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.negSucc 0, _ => map_zero _
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat (_ + 1), _, _ => rfl
    | Int.ofNat (_ + 1), Int.negSucc _, Int.ofNat _, _ => rfl
    | Int.ofNat (_ + 1), Int.negSucc _, Int.negSucc _, _ => map_zero _
    | Int.negSucc _, Int.ofNat 0, Int.negSucc 0, _ => map_zero _
    | Int.negSucc _, Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.negSucc _, Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, Int.negSucc _, Int.ofNat _, _ => rfl
    | Int.negSucc i, Int.negSucc j, Int.negSucc k, x =>
        C.d_comp (Int.negSucc i) (Int.negSucc j) (Int.negSucc k) x

/-- The strictly natural truncation morphism $p_C : C \to \tau_{\le 0} C$. -/
def postnikov0Map (C : ChainComplexZ) : ChainMap C (postnikov0 C) where
  f
    | Int.ofNat 0 => QuotientAddGroup.mk' (C.d 1 0).range
    | Int.ofNat (_ + 1) => 0
    | Int.negSucc k => AddMonoidHom.id (C.grp (Int.negSucc k))
  comm
    | Int.ofNat 0, Int.negSucc 0, x => by
        change C.d 0 (Int.negSucc 0) x =
          postnikov0D0 C (QuotientAddGroup.mk' (C.d 1 0).range x)
        rw [QuotientAddGroup.mk'_apply, postnikov0D0, QuotientAddGroup.lift_mk]
    | Int.ofNat 0, Int.ofNat 0, x => by
        have h0 : C.d 0 0 = 0 := C.shape 0 0 (by omega)
        change QuotientAddGroup.mk' (C.d 1 0).range (C.d 0 0 x) = 0
        rw [h0, AddMonoidHom.zero_apply, map_zero]
    | Int.ofNat 0, Int.ofNat (_ + 1), _ => rfl
    | Int.ofNat 0, Int.negSucc (k + 1), x => by
        have h0 : C.d 0 (Int.negSucc (k + 1)) = 0 := C.shape 0 (Int.negSucc (k + 1)) (by omega)
        change C.d 0 (Int.negSucc (k + 1)) x = 0
        rw [h0, AddMonoidHom.zero_apply]
    | Int.ofNat 1, Int.ofNat 0, x => by
        change QuotientAddGroup.mk' (C.d 1 0).range (C.d 1 0 x) = 0
        rw [QuotientAddGroup.mk'_apply,
            (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)]
    | Int.ofNat (i + 2), Int.ofNat 0, x => by
        have h0 : C.d (Int.ofNat (i + 2)) 0 = 0 :=
          C.shape (Int.ofNat (i + 2)) 0 (by change (i + 2 : ℤ) ≠ 1; omega)
        change QuotientAddGroup.mk' (C.d 1 0).range (C.d (Int.ofNat (i + 2)) 0 x) = 0
        rw [h0, AddMonoidHom.zero_apply, map_zero]
    | Int.ofNat (_ + 1), Int.ofNat (_ + 1), _ => rfl
    | Int.ofNat (i + 1), Int.negSucc k, x => by
        have h0 : C.d (Int.ofNat (i + 1)) (Int.negSucc k) = 0 :=
          C.shape (Int.ofNat (i + 1)) (Int.negSucc k) (by simp [Int.negSucc_eq]; omega)
        change C.d (Int.ofNat (i + 1)) (Int.negSucc k) x = 0
        rw [h0, AddMonoidHom.zero_apply]
    | Int.negSucc i, Int.ofNat 0, x => by
        have h0 : C.d (Int.negSucc i) 0 = 0 := C.shape (Int.negSucc i) 0 (by omega)
        change QuotientAddGroup.mk' (C.d 1 0).range (C.d (Int.negSucc i) 0 x) = 0
        rw [h0, AddMonoidHom.zero_apply, map_zero]
    | Int.negSucc _, Int.ofNat (_ + 1), _ => rfl
    | Int.negSucc _, Int.negSucc _, _ => rfl

/-- Functorial action $\tau_{\le 0}(\varphi) : \tau_{\le 0} C \to \tau_{\le 0} D$. -/
def postnikov0Functor {C D : ChainComplexZ} (φ : ChainMap C D) :
    ChainMap (postnikov0 C) (postnikov0 D) where
  f
    | Int.ofNat 0 =>
        QuotientAddGroup.map (C.d 1 0).range (D.d 1 0).range (φ.f 0) (by
          rintro x ⟨y, rfl⟩
          exact ⟨φ.f 1 y, (φ.comm 1 0 y).symm⟩)
    | Int.ofNat (_ + 1) => 0
    | Int.negSucc k => φ.f (Int.negSucc k)
  comm
    | Int.ofNat 0, Int.negSucc 0, x => by
        refine QuotientAddGroup.induction_on x (fun c => ?_)
        change φ.f (Int.negSucc 0) (postnikov0D0 C (QuotientAddGroup.mk c)) =
          postnikov0D0 D
            (QuotientAddGroup.map (C.d 1 0).range (D.d 1 0).range (φ.f 0)
              (by rintro y ⟨z, rfl⟩; exact ⟨φ.f 1 z, (φ.comm 1 0 z).symm⟩)
              (QuotientAddGroup.mk c))
        rw [postnikov0D0, QuotientAddGroup.lift_mk, QuotientAddGroup.map_mk,
            postnikov0D0, QuotientAddGroup.lift_mk, φ.comm 0 (Int.negSucc 0) c]
    | Int.ofNat 0, Int.ofNat 0, _ => by
        change QuotientAddGroup.map _ _ _ _ (0 : C.grp 0 ⧸ (C.d 1 0).range) = 0
        exact map_zero _
    | Int.ofNat 0, Int.ofNat (_ + 1), _ => rfl
    | Int.ofNat 0, Int.negSucc (_ + 1), _ => by
        change φ.f _ 0 = 0
        exact map_zero _
    | Int.ofNat (_ + 1), Int.ofNat 0, _ => by
        change QuotientAddGroup.map _ _ _ _ (0 : C.grp 0 ⧸ (C.d 1 0).range) = 0
        exact map_zero _
    | Int.ofNat (_ + 1), Int.ofNat (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), Int.negSucc _, _ => by
        change φ.f _ 0 = 0
        exact map_zero _
    | Int.negSucc _, Int.ofNat 0, _ => by
        change QuotientAddGroup.map _ _ _ _ (0 : C.grp 0 ⧸ (C.d 1 0).range) = 0
        exact map_zero _
    | Int.negSucc _, Int.ofNat (_ + 1), _ => rfl
    | Int.negSucc i, Int.negSucc j, x => φ.comm (Int.negSucc i) (Int.negSucc j) x

/-- Shifted reduced chain complex of the pointed interval $I$. -/
abbrev shiftedIntervalGrp : ℤ → Type
  | Int.ofNat 0 => ℤ
  | Int.negSucc 0 => ℤ
  | _ => PUnit

instance : ∀ n, AddCommGroup (shiftedIntervalGrp n)
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup ℤ)
  | Int.negSucc 0 => inferInstanceAs (AddCommGroup ℤ)
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc (_ + 1) => inferInstanceAs (AddCommGroup PUnit)

def shiftedIntervalChain : ChainComplexZ where
  grp := shiftedIntervalGrp
  inst _ := inferInstance
  d
    | Int.ofNat 0, Int.negSucc 0 => AddMonoidHom.id ℤ
    | _, _ => 0
  shape
    | Int.ofNat 0, Int.negSucc 0, h => False.elim (h rfl)
    | Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, _, _ => rfl
  d_comp
    | Int.ofNat 0, Int.negSucc 0, Int.ofNat _, _ => rfl
    | Int.ofNat 0, Int.negSucc 0, Int.negSucc _, _ => rfl
    | Int.ofNat 0, Int.ofNat _, _, _ => map_zero _
    | Int.ofNat 0, Int.negSucc (_ + 1), _, _ => map_zero _
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.negSucc 0, _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat (_ + 1), _, _ => rfl
    | Int.ofNat (_ + 1), Int.negSucc _, _, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.negSucc 0, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.negSucc _, Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, Int.negSucc _, _, _ => rfl

/-- Shifted reduced chain complex of the pointed 2-gon $S^1_{(2)}$. -/
abbrev shiftedTwoGonGrp : ℤ → Type
  | Int.ofNat 0 => ℤ × ℤ
  | Int.negSucc 0 => ℤ
  | _ => PUnit

instance : ∀ n, AddCommGroup (shiftedTwoGonGrp n)
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  | Int.negSucc 0 => inferInstanceAs (AddCommGroup ℤ)
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc (_ + 1) => inferInstanceAs (AddCommGroup PUnit)

def shiftedTwoGonChain : ChainComplexZ where
  grp := shiftedTwoGonGrp
  inst _ := inferInstance
  d
    | Int.ofNat 0, Int.negSucc 0 =>
        { toFun := fun p : ℤ × ℤ => p.1 - p.2
          map_zero' := rfl
          map_add' := fun p q => by
            change (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2)
            omega }
    | _, _ => 0
  shape
    | Int.ofNat 0, Int.negSucc 0, h => False.elim (h rfl)
    | Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, _, _ => rfl
  d_comp
    | Int.ofNat 0, Int.negSucc 0, Int.ofNat _, _ => rfl
    | Int.ofNat 0, Int.negSucc 0, Int.negSucc _, _ => rfl
    | Int.ofNat 0, Int.ofNat _, _, _ => map_zero _
    | Int.ofNat 0, Int.negSucc (_ + 1), _, _ => map_zero _
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.negSucc 0, _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.ofNat (_ + 1), Int.ofNat (_ + 1), _, _ => rfl
    | Int.ofNat (_ + 1), Int.negSucc _, _, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.negSucc 0, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.ofNat _, _ => rfl
    | Int.negSucc _, Int.ofNat 0, Int.negSucc (_ + 1), _ => rfl
    | Int.negSucc _, Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, Int.negSucc _, _, _ => rfl

/-- Transport a pointed simplicial map along an equality of domain spaces. -/
def castSSetMap {X Y Z : PointedSSet} (h : X = Y) (f : PointedSSetMap X Z) :
    PointedSSetMap Y Z :=
  h ▸ f

/-- **Main Theorem (Realizing the 0-th Postnikov Truncation in Symmetric Spectra)**:
1. **Sphere spectrum**: The strict Hurewicz morphism $h : \mathbb{S} \to H\mathbb{Z}$
   sends the fundamental 2-cycle $z_2 \in \ker(\partial_2) \subseteq \tilde{C}_2(S^2)$
   to itself with $\deg_2(h_\sharp(z_2)) = 1$, while $\deg_2$ vanishes on $\mathrm{im}(\partial_3)$.
2. **Non-cofibrant obstruction ($\Sigma_2$-equivariance)**: For any symmetric spectrum $E$
   whose level-2 space is $S^2$ with trivial $\Sigma_2$-action, every strict morphism
   $f : E \to H\mathbb{Z}$ satisfies $\deg_2((f_2)_\sharp(z_2)) = 0$.
3. **Cofibrant naturality obstruction**: For $S^1_{(2)}$, $z_1 = e_0 + e_1$ is a 1-cycle
   with $\omega(z_1) = 1$ and $\omega$ vanishes on $\mathrm{im}(\partial_2)$; yet for any
   pointed simplicial sets $T_0$ (strictly terminal, modeling $H(0) = \tilde{0}(\mathbb{S})$)
   and $Y$, and any pointed simplicial maps $\eta_0 : I \to T_0$, $\eta_1 : I^{\mathrm{op}} \to T_0$,
   $\eta : S^1_{(2)} \to \tilde{\mathbb{Z}}(Y)$, $g_0, g_1 : T_0 \to \tilde{\mathbb{Z}}(Y)$
   satisfying naturality on $i_0$ and $i_1$, the induced chain map $\eta_\sharp$ sends $z_1$ to $0$.
4. **Positive functorial construction ($\tau_{\le 0}$ on chain complexes)**: The truncation
   $p_C : C \to \tau_{\le 0} C$ is strictly natural, induces a bijection on $H_0(C)$ and on
   $H_n(C)$ for all $n < 0$, kills $H_n(\tau_{\le 0} C)$ for all $n > 0$, and on the shifted
   chain complex of $I$ produces a weakly contractible yet non-terminal degree-0 group,
   while on $S^1_{(2)}$ it induces a bijection on $H_0 \cong \mathbb{Z}$. -/
theorem main :
    -- (1) Sphere spectrum Hurewicz map & degree-2 homology of S^2
    (reducedBoundary (sphereSSet 2) 1 s2FundCycle = 0 ∧
     (∀ c : ReducedChain (sphereSSet 2) 3, s2Deg (reducedBoundary (sphereSSet 2) 2 c) = 0) ∧
     s2Deg (evalLinChainMap (hurewiczSpectrumMap.levelMap 2) 2 s2FundCycle) = 1) ∧
    -- (2) Non-cofibrant Sigma_2-equivariance obstruction
    (∀ (E : SymSpectrum) (hE : IsTrivialSwap2 E)
       (f : SymSpectrumMap E (eilenbergMacLane ℤ)),
      s2Deg (evalLinChainMap (castSSetMap hE.1 (f.levelMap 2)) 2 s2FundCycle) = 0) ∧
    -- (3) Cofibrant naturality obstruction on I, I^op -> S^1_(2)
    (reducedBoundary twoGon 0 twoGonFundCycle = 0 ∧
     (∀ c : ReducedChain twoGon 2, twoGonDeg (reducedBoundary twoGon 1 c) = 0) ∧
     twoGonDeg twoGonFundCycle = 1 ∧
     (∀ (T₀ Y : PointedSSet), IsTerminalSSet T₀ →
       ∀ (η₀ : PointedSSetMap interval0 T₀) (η₁ : PointedSSetMap interval1 T₀)
         (η : PointedSSetMap twoGon (reducedLin ℤ Y))
         (g₀ g₁ : PointedSSetMap T₀ (reducedLin ℤ Y)),
       (∀ q x, η.toFun q (incl0.toFun q x) = g₀.toFun q (η₀.toFun q x)) →
       (∀ q x, η.toFun q (incl1.toFun q x) = g₁.toFun q (η₁.toFun q x)) →
       evalLinChainMap η 1 twoGonFundCycle = 0)) ∧
    -- (4) Positive functorial construction: tau_{<=0} on Z-graded chain complexes
    ((∀ (C D : ChainComplexZ) (φ : ChainMap C D) (n : ℤ) (x : C.grp n),
        ((postnikov0Functor φ).comp (postnikov0Map C)).f n x =
          ((postnikov0Map D).comp φ).f n x) ∧
     (∀ (C : ChainComplexZ), Function.Bijective (inducedHomology (postnikov0Map C) 0)) ∧
     (∀ (C : ChainComplexZ) (n : ℤ), n > 0 → Subsingleton (Homology (postnikov0 C) n)) ∧
     (∀ (C : ChainComplexZ) (n : ℤ), n < 0 →
        Function.Bijective (inducedHomology (postnikov0Map C) n)) ∧
     (∀ n : ℤ, Subsingleton (Homology (postnikov0 shiftedIntervalChain) n)) ∧
     (∃ x : (postnikov0 shiftedIntervalChain).grp 0, x ≠ 0) ∧
     (∃ e : Homology (postnikov0 shiftedTwoGonChain) 0 ≃+ ℤ,
        e (QuotientAddGroup.mk ⟨(postnikov0Map shiftedTwoGonChain).f 0
            ((1, 1) : shiftedTwoGonChain.grp 0), by
          let z : shiftedTwoGonChain.grp 0 := (1, 1)
          have h0 : postnikov0D0 shiftedTwoGonChain (QuotientAddGroup.mk z) = 0 := by
            change QuotientAddGroup.lift (shiftedTwoGonChain.d 1 0).range
              (shiftedTwoGonChain.d 0 (Int.negSucc 0)) _ (QuotientAddGroup.mk z) = 0
            exact rfl
          exact h0⟩) = 1)) := by
  sorry

end OMA.S_mo_296519
