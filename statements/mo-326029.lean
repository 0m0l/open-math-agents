import Mathlib.Init

/-!
# MathOverflow 326029: Does `Ex^∞` Preserve Homotopy Inverse Limits of `∞`-Categories?

Reference: https://mathoverflow.net/questions/326029/does-ex%E2%88%9E-send-homotopy-inverse-limits-of-%E2%88%9E-categories-to-homotopy-inverse-limit

Question (Steve): Let `D` be an inversely-directed poset and `F : D → Cat_∞` an injectively
fibrant diagram of `∞`-categories with respect to the Joyal model structure. Is the canonical
map `Ex^∞(lim F) → lim Ex^∞(F)` always a weak homotopy equivalence? If not, does it hold when
every `F(d)` is isomorphic to the nerve of a poset?

Answer (Denis-Charles Cisinski, citing R. W. Thomason, *Cat as a closed model category*): **NO**
to both questions. Even for an injectively fibrant inverse tower `F : ℕᵒᵖ → sSet` in which every
`F(n)` is isomorphic to the nerve of a finite poset (and every transition map is a Joyal
fibration), the canonical map `Ex^∞(lim F) → lim Ex^∞(F)` fails to be injective on `π₀` (hence
is not a weak homotopy equivalence): `lim Ex^∞(F)` is path-connected (`π₀` is a singleton), while
`Ex^∞(lim F)` has distinct connected components.

We formalize from first principles:
1. The simplex category `Δ`, simplicial sets `SSet`, posets `Poset`, finite posets `FinPoset`,
   and the nerve functor `nerve : Poset → SSet`.
2. Inner horns, quasi-categories (`IsQuasiCategory`), categorical isomorphisms, Joyal fibrations
   (`IsJoyalFibration` = inner fibration + isofibration), and injectively fibrant inverse towers
   (`IsInjectivelyFibrantTower`).
3. Kan's barycentric subdivision `Sd`, Kan's functor `Ex`, the natural unit `exUnit : X → Ex X`,
   and `Ex^∞` as the sequential colimit `colim_m Ex^m X`, together with the canonical comparison
   map `exInfLimMap F : Ex^∞(lim F) → lim Ex^∞(F)`.
4. Connected components `π₀` and the refutation of both parts of the question, alongside general
   `π₀`-invariance of `X → Ex^∞ X` and the positive finite/constant-tower contrast.
-/

namespace OMA.S_mo_326029

/-- A morphism `[m] → [n]` in the simplex category `Δ`: an order-preserving map
`Fin (m + 1) → Fin (n + 1)`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → (toFun a).val ≤ (toFun b).val

/-- Identity morphism in `Δ`. -/
def monoId (n : Nat) : MonoMap n n where
  toFun := fun i => i
  mono := fun h => h

/-- Composition of morphisms in `Δ`. -/
def monoComp {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) : MonoMap l n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun h => g.mono (f.mono h)

/-- The `j`-th coface map `δ_j : [m] → [m + 1]` skipping `j : Fin (m + 2)`. -/
def faceMono {m : Nat} (j : Fin (m + 2)) : MonoMap m (m + 1) where
  toFun := fun i =>
    if i.val < j.val then
      ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m + 1))⟩
    else
      ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  mono := by
    intro a b hab
    split
    · split
      · exact hab
      · dsimp only; omega
    · split
      · dsimp only; omega
      · dsimp only; omega

/-- The unique map `[m] → [0]` in `Δ`. -/
def toZeroMono (m : Nat) : MonoMap m 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  mono := fun _ => Nat.le_refl 0

/-- A simplicial set: a contravariant functor `Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (monoId n) x = x
  map_comp : ∀ {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) (x : obj n),
    map (monoComp g f) x = map f (map g x)

/-- A morphism of simplicial sets (natural transformation). -/
structure SSetHom (X Y : SSet) where
  toFun : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (f : MonoMap m n) (x : X.obj n),
    toFun m (X.map f x) = Y.map f (toFun n x)

/-- Identity morphism of simplicial sets. -/
def ssetId (X : SSet) : SSetHom X X where
  toFun := fun _ x => x
  naturality := fun _ _ => rfl

/-- Composition of morphisms of simplicial sets. -/
def ssetComp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  toFun := fun n x => g.toFun n (f.toFun n x)
  naturality := fun α x => by rw [f.naturality, g.naturality]

/-- Isomorphism of simplicial sets. -/
structure SSetIso (X Y : SSet) where
  toHom : SSetHom X Y
  invHom : SSetHom Y X
  left_inv : ∀ n (x : X.obj n), invHom.toFun n (toHom.toFun n x) = x
  right_inv : ∀ n (y : Y.obj n), toHom.toFun n (invHom.toFun n y) = y

/-- A partially ordered set. -/
structure Poset where
  carrier : Type
  le : carrier → carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y

/-- A finite poset, witnessed by an explicit bijection with `Fin card`. -/
structure FinPoset extends Poset where
  card : Nat
  toFin : carrier → Fin card
  fromFin : Fin card → carrier
  left_inv : ∀ x, fromFin (toFin x) = x
  right_inv : ∀ i, toFin (fromFin i) = i

/-- A monotone map between posets. -/
structure PosetHom (P Q : Poset) where
  toFun : P.carrier → Q.carrier
  mono : ∀ {x y}, P.le x y → Q.le (toFun x) (toFun y)

/-- An `n`-simplex in the nerve of a poset `P`: an order-preserving map `[n] → P`. -/
structure NerveSimplex (P : Poset) (n : Nat) where
  vertex : Fin (n + 1) → P.carrier
  mono : ∀ {a b : Fin (n + 1)}, a.val ≤ b.val → P.le (vertex a) (vertex b)

/-- The nerve `N(P)` of a poset `P` as a simplicial set. -/
def nerve (P : Poset) : SSet where
  obj := NerveSimplex P
  map := fun f s =>
    { vertex := fun i => s.vertex (f.toFun i)
      mono := fun h => s.mono (f.mono h) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The functorial action of the nerve on monotone maps of posets. -/
def nerveMap {P Q : Poset} (φ : PosetHom P Q) : SSetHom (nerve P) (nerve Q) where
  toFun := fun _ s =>
    { vertex := fun i => φ.toFun (s.vertex i)
      mono := fun h => φ.mono (s.mono h) }
  naturality := fun _ _ => rfl

/-- An inner horn `Λ^{m+2}_i → X` with `0 < i < m + 2`. -/
structure InnerHorn (X : SSet) (m : Nat) (i : Fin (m + 3)) where
  inner_low : 0 < i.val
  inner_high : i.val < m + 2
  faces : ∀ j : Fin (m + 3), j ≠ i → X.obj (m + 1)
  compat : ∀ (a b : Fin (m + 3)) (hab : a.val < b.val) (ha : a ≠ i) (hb : b ≠ i),
    X.map (faceMono ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩) (faces b hb) =
      X.map (faceMono ⟨b.val - 1, by omega⟩) (faces a ha)

/-- Joyal fibrancy (`∞`-category / quasi-category): every inner horn `Λ^{m+2}_i → X` has a filler. -/
def IsQuasiCategory (X : SSet) : Prop :=
  ∀ (m : Nat) (i : Fin (m + 3)) (h : InnerHorn X m i),
    ∃ σ : X.obj (m + 2), ∀ (j : Fin (m + 3)) (hj : j ≠ i), X.map (faceMono j) σ = h.faces j hj

/-- A 1-simplex `e` in `X` is a categorical isomorphism (equivalence) if it admits a two-sided
homotopy inverse `e'` witnessed by 2-simplices. -/
def IsIso1 (X : SSet) (e : X.obj 1) : Prop :=
  ∃ (e' : X.obj 1) (α β : X.obj 2),
    X.map (faceMono ⟨2, by decide⟩) α = e ∧
    X.map (faceMono ⟨0, by decide⟩) α = e' ∧
    X.map (faceMono ⟨1, by decide⟩) α = X.map (toZeroMono 1) (X.map (faceMono ⟨1, by decide⟩) e) ∧
    X.map (faceMono ⟨2, by decide⟩) β = e' ∧
    X.map (faceMono ⟨0, by decide⟩) β = e ∧
    X.map (faceMono ⟨1, by decide⟩) β = X.map (toZeroMono 1) (X.map (faceMono ⟨0, by decide⟩) e)

/-- A Joyal fibration (inner fibration + isofibration) between simplicial sets. -/
def IsJoyalFibration {X Y : SSet} (p : SSetHom X Y) : Prop :=
  (∀ (m : Nat) (i : Fin (m + 3)) (h : InnerHorn X m i) (τ : Y.obj (m + 2)),
    (∀ (j : Fin (m + 3)) (hj : j ≠ i), Y.map (faceMono j) τ = p.toFun (m + 1) (h.faces j hj)) →
    ∃ σ : X.obj (m + 2),
      p.toFun (m + 2) σ = τ ∧
      ∀ (j : Fin (m + 3)) (hj : j ≠ i), X.map (faceMono j) σ = h.faces j hj) ∧
  (∀ (x : X.obj 0) (e : Y.obj 1),
    IsIso1 Y e →
    Y.map (faceMono ⟨1, by decide⟩) e = p.toFun 0 x →
    ∃ eLift : X.obj 1,
      IsIso1 X eLift ∧
      X.map (faceMono ⟨1, by decide⟩) eLift = x ∧
      p.toFun 1 eLift = e)

/-- An inverse tower `F : ℕᵒᵖ → SSet`. -/
structure InvTower where
  obj : Nat → SSet
  proj : ∀ n : Nat, SSetHom (obj (n + 1)) (obj n)

/-- An inverse tower is injectively fibrant in the Joyal model structure when every object is a
quasi-category and every transition map `F(n + 1) → F(n)` is a Joyal fibration. -/
def IsInjectivelyFibrantTower (F : InvTower) : Prop :=
  (∀ n, IsQuasiCategory (F.obj n)) ∧ (∀ n, IsJoyalFibration (F.proj n))

/-- A constant inverse tower at a simplicial set `X`. -/
def constTower (X : SSet) : InvTower where
  obj := fun _ => X
  proj := fun _ => ssetId X

/-- A compatible thread of `k`-simplices in an inverse tower `F`. -/
structure LimSimplex (F : InvTower) (k : Nat) where
  val : ∀ n : Nat, (F.obj n).obj k
  compat : ∀ n : Nat, (F.proj n).toFun k (val (n + 1)) = val n

/-- The inverse limit `lim F` of a tower `F : ℕᵒᵖ → SSet`. -/
def towerLim (F : InvTower) : SSet where
  obj := LimSimplex F
  map := fun α x =>
    { val := fun n => (F.obj n).map α (x.val n)
      compat := fun n => by rw [(F.proj n).naturality, x.compat n] }
  map_id := fun n x => by
    cases x with | mk v c =>
      congr
      funext k
      exact (F.obj k).map_id n (v k)
  map_comp := fun g f x => by
    cases x with | mk v c =>
      congr
      funext k
      exact (F.obj k).map_comp g f (v k)

/-- Projection `lim F → F(n)` from the inverse limit of a tower. -/
def towerLimProj (F : InvTower) (n : Nat) : SSetHom (towerLim F) (F.obj n) where
  toFun := fun _ x => x.val n
  naturality := fun _ _ => rfl

/-- Nonempty subsets of `Fin (n + 1)`, forming the poset whose nerve is Kan's barycentric
subdivision `Sd(Δ^n)`. -/
structure NonemptySubset (n : Nat) where
  mem : Fin (n + 1) → Bool
  nonempty : ∃ i : Fin (n + 1), mem i = true

/-- The poset of nonempty subsets of `Fin (n + 1)` ordered by inclusion. -/
def SdPoset (n : Nat) : Poset where
  carrier := NonemptySubset n
  le := fun s t => ∀ i : Fin (n + 1), s.mem i = true → t.mem i = true
  le_refl := fun _ _ h => h
  le_trans := fun h1 h2 i hi => h2 i (h1 i hi)
  le_antisymm := by
    intro s t hst hts
    cases s with | mk sm sne =>
      cases t with | mk tm tne =>
        have heq : sm = tm := by
          funext i
          cases hsi : sm i <;> cases hti : tm i
          · rfl
          · have := hts i hti; dsimp only at this; rw [hsi] at this; exact Bool.noConfusion this
          · have := hst i hsi; dsimp only at this; rw [hti] at this; exact Bool.noConfusion this
          · rfl
        subst heq
        rfl

/-- Kan's barycentric subdivision `Sd(Δ^n) = N(SdPoset n)`. -/
def Sd (n : Nat) : SSet := nerve (SdPoset n)

/-- Constructive boolean existence check on `Fin (m + 1)` bundled with its specification. -/
def finAny {m : Nat} (p : Fin (m + 1) → Bool) :
    { b : Bool // b = true ↔ ∃ i : Fin (m + 1), p i = true } :=
  let rec loop : (k : Nat) → k ≤ m + 1 →
      { b : Bool // b = true ↔ ∃ i : Fin (m + 1), i.val < k ∧ p i = true }
    | 0, _ => ⟨false, ⟨fun h => Bool.noConfusion h,
        fun ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi)⟩⟩
    | k + 1, hk =>
      let prev := loop k (Nat.le_of_succ_le hk)
      ⟨p ⟨k, hk⟩ || prev.val, by
        constructor
        · intro h
          cases hp : p ⟨k, hk⟩
          · rw [hp, Bool.false_or] at h
            rcases prev.property.mp h with ⟨i, hi, hpi⟩
            exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k), hpi⟩
          · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩
        · rintro ⟨i, hi, hpi⟩
          match Nat.decEq i.val k with
          | isTrue heq =>
            have hfin : i = ⟨k, hk⟩ := Fin.ext heq
            subst hfin
            rw [hpi, Bool.true_or]
          | isFalse hne =>
            have hlt : i.val < k := by omega
            have hrec := prev.property.mpr ⟨i, hlt, hpi⟩
            rw [hrec, Bool.or_true]⟩
  let res := loop (m + 1) (Nat.le_refl (m + 1))
  ⟨res.val, ⟨fun h => by rcases res.property.mp h with ⟨i, _, hi⟩; exact ⟨i, hi⟩,
             fun ⟨i, hi⟩ => res.property.mpr ⟨i, i.isLt, hi⟩⟩⟩

/-- Direct image of a nonempty subset along `f : MonoMap m n`. -/
def sdPosetMap {m n : Nat} (f : MonoMap m n) : PosetHom (SdPoset m) (SdPoset n) where
  toFun := fun s =>
    { mem := fun j => (finAny (fun i => s.mem i && decide (f.toFun i = j))).val
      nonempty := by
        rcases s.nonempty with ⟨i, hi⟩
        refine ⟨f.toFun i, (finAny _).property.mpr ⟨i, ?_⟩⟩
        rw [hi]
        simp }
  mono := by
    intro s t hst j hj
    dsimp only at hj ⊢
    rcases (finAny _).property.mp hj with ⟨i, hi⟩
    cases hsi : s.mem i
    · rw [hsi, Bool.false_and] at hi; exact Bool.noConfusion hi
    · rw [hsi, Bool.true_and] at hi
      exact (finAny _).property.mpr ⟨i, by rw [hst i hsi, hi]; rfl⟩

/-- Functorial action `Sd(f) : Sd(Δ^m) → Sd(Δ^n)` of Kan's barycentric subdivision. -/
def SdMap {m n : Nat} (f : MonoMap m n) : SSetHom (Sd m) (Sd n) :=
  nerveMap (sdPosetMap f)

/-- Kan's functor `Ex(X)`: `Ex(X)_n = Hom_{sSet}(Sd(Δ^n), X)`. -/
def Ex (X : SSet) : SSet where
  obj := fun n => SSetHom (Sd n) X
  map := fun f φ => ssetComp φ (SdMap f)
  map_id := fun n φ => by
    cases φ with | mk tf nat =>
      dsimp [ssetComp]
      have hfn : (fun k s => tf k ((SdMap (monoId n)).toFun k s)) = tf := by
        funext k s
        have hs : (SdMap (monoId n)).toFun k s = s := by
          cases s with | mk v mv =>
            dsimp [SdMap, nerveMap]
            have hv : (fun i => (sdPosetMap (monoId n)).toFun (v i)) = v := by
              funext i
              apply (SdPoset n).le_antisymm
              · intro j hj
                dsimp [sdPosetMap] at hj
                rcases (finAny _).property.mp hj with ⟨a, ha⟩
                cases hsa : (v i).mem a
                · rw [hsa, Bool.false_and] at ha; exact Bool.noConfusion ha
                · rw [hsa, Bool.true_and] at ha
                  have haj : a = j := of_decide_eq_true ha
                  subst haj
                  exact hsa
              · intro j hj
                dsimp [sdPosetMap]
                exact (finAny _).property.mpr ⟨j, by rw [hj]; simp [monoId]⟩
            congr
        rw [hs]
      congr
  map_comp := fun {l m n} g f φ => by
    cases φ with | mk tf nat =>
      dsimp [ssetComp]
      have hfn : (fun k s => tf k ((SdMap (monoComp g f)).toFun k s)) =
          (fun k s => tf k ((SdMap g).toFun k ((SdMap f).toFun k s))) := by
        funext k s
        have hs : (SdMap (monoComp g f)).toFun k s = (SdMap g).toFun k ((SdMap f).toFun k s) := by
          cases s with | mk v mv =>
            dsimp [SdMap, nerveMap]
            have hv : (fun i => (sdPosetMap (monoComp g f)).toFun (v i)) =
                (fun i => (sdPosetMap g).toFun ((sdPosetMap f).toFun (v i))) := by
              funext i
              apply (SdPoset n).le_antisymm
              · intro r hr
                dsimp [sdPosetMap] at hr ⊢
                rcases (finAny _).property.mp hr with ⟨a, ha⟩
                cases hsa : (v i).mem a
                · rw [hsa, Bool.false_and] at ha; exact Bool.noConfusion ha
                · rw [hsa, Bool.true_and] at ha
                  have hgf : g.toFun (f.toFun a) = r := of_decide_eq_true ha
                  refine (finAny _).property.mpr ⟨f.toFun a, ?_⟩
                  have hfmem : (finAny (fun b => (v i).mem b && decide (f.toFun b = f.toFun a))).val = true :=
                    (finAny _).property.mpr ⟨a, by rw [hsa]; simp⟩
                  rw [hfmem, hgf]; simp
              · intro r hr
                dsimp [sdPosetMap] at hr ⊢
                rcases (finAny _).property.mp hr with ⟨b, hb⟩
                cases hfb : (finAny (fun a => (v i).mem a && decide (f.toFun a = b))).val
                · rw [hfb, Bool.false_and] at hb; exact Bool.noConfusion hb
                · rw [hfb, Bool.true_and] at hb
                  have hgb : g.toFun b = r := of_decide_eq_true hb
                  rcases (finAny _).property.mp hfb with ⟨a, ha⟩
                  cases hsa : (v i).mem a
                  · rw [hsa, Bool.false_and] at ha; exact Bool.noConfusion ha
                  · rw [hsa, Bool.true_and] at ha
                    have hfa : f.toFun a = b := of_decide_eq_true ha
                    refine (finAny _).property.mpr ⟨a, ?_⟩
                    rw [hsa]
                    have hcomp : (monoComp g f).toFun a = r := by dsimp [monoComp]; rw [hfa, hgb]
                    rw [hcomp]; simp
            congr
        rw [hs]
      congr

/-- Functorial action `Ex(f) : Ex(X) → Ex(Y)` of Kan's `Ex`. -/
def ExMap {X Y : SSet} (f : SSetHom X Y) : SSetHom (Ex X) (Ex Y) where
  toFun := fun _ φ => ssetComp f φ
  naturality := fun _ _ => rfl

/-- Largest element of a nonempty subset of `Fin (n + 1)` bundled with its maximum property
(the last-vertex map `Sd(Δ^n) → Δ^n`). -/
def lastVertex {n : Nat} (s : NonemptySubset n) :
    { v : Fin (n + 1) // s.mem v = true ∧ ∀ i : Fin (n + 1), s.mem i = true → i.val ≤ v.val } :=
  let rec loop : (k : Nat) → (hk : k ≤ n + 1) →
      (∃ i : Fin (n + 1), i.val < k ∧ s.mem i = true) →
      { v : Fin (n + 1) // s.mem v = true ∧ ∀ i : Fin (n + 1), i.val < k → s.mem i = true → i.val ≤ v.val }
    | 0, _, hne => False.elim (by rcases hne with ⟨_, hi, _⟩; exact Nat.not_lt_zero _ hi)
    | k + 1, hk, hne =>
      if hmem : s.mem ⟨k, hk⟩ = true then
        ⟨⟨k, hk⟩, hmem, fun _ hi _ => by dsimp only; omega⟩
      else
        have hprev : ∃ i : Fin (n + 1), i.val < k ∧ s.mem i = true := by
          rcases hne with ⟨i, hi, hsi⟩
          match Nat.decEq i.val k with
          | isTrue heq =>
            have hfin : i = ⟨k, hk⟩ := Fin.ext heq
            subst hfin
            exact False.elim (hmem hsi)
          | isFalse hne => exact ⟨i, by omega, hsi⟩
        let prev := loop k (Nat.le_of_succ_le hk) hprev
        ⟨prev.val, prev.property.1, fun i hi hsi => by
          match Nat.decEq i.val k with
          | isTrue heq =>
            have hfin : i = ⟨k, hk⟩ := Fin.ext heq
            subst hfin
            exact False.elim (hmem hsi)
          | isFalse hne => exact prev.property.2 i (by omega) hsi⟩
  let res := loop (n + 1) (Nat.le_refl (n + 1)) (by rcases s.nonempty with ⟨i, hi⟩; exact ⟨i, i.isLt, hi⟩)
  ⟨res.val, res.property.1, fun i hsi => res.property.2 i i.isLt hsi⟩

/-- Kan's natural inclusion `e_X : X → Ex(X)` induced by the last-vertex map `Sd(Δ^n) → Δ^n`. -/
def exUnit (X : SSet) : SSetHom X (Ex X) where
  toFun := fun n x =>
    { toFun := fun k s =>
        X.map { toFun := fun i => (lastVertex (s.vertex i)).val,
                mono := fun h => (lastVertex _).property.2 _ (s.mono h _ (lastVertex _).property.1) } x
      naturality := fun α s => by
        rw [← X.map_comp]
        rfl }
  naturality := fun {m n} f x => by
    dsimp [Ex, ssetComp]
    have hfn : (fun k (s : NerveSimplex (SdPoset m) k) =>
        X.map { toFun := fun i => (lastVertex (s.vertex i)).val,
                mono := fun h => (lastVertex _).property.2 _ (s.mono h _ (lastVertex _).property.1) } (X.map f x)) =
      (fun k (s : NerveSimplex (SdPoset m) k) =>
        X.map { toFun := fun i => (lastVertex (((SdMap f).toFun k s).vertex i)).val,
                mono := fun h => (lastVertex _).property.2 _ (((SdMap f).toFun k s).mono h _ (lastVertex _).property.1) } x) := by
      funext k s
      rw [← X.map_comp]
      congr 1
      have hlv : (fun i => f.toFun (lastVertex (s.vertex i)).val) =
          (fun i => (lastVertex (((SdMap f).toFun k s).vertex i)).val) := by
        funext i
        apply Fin.ext
        apply Nat.le_antisymm
        · have hs := (lastVertex (s.vertex i)).property.1
          have hfmem : (((SdMap f).toFun k s).vertex i).mem (f.toFun (lastVertex (s.vertex i)).val) = true := by
            dsimp [SdMap, nerveMap, sdPosetMap]
            exact (finAny _).property.mpr ⟨(lastVertex (s.vertex i)).val, by rw [hs]; simp⟩
          exact (lastVertex (((SdMap f).toFun k s).vertex i)).property.2 _ hfmem
        · have hmem := (lastVertex (((SdMap f).toFun k s).vertex i)).property.1
          dsimp [SdMap, nerveMap, sdPosetMap] at hmem
          rcases (finAny _).property.mp hmem with ⟨a, ha⟩
          cases hsa : (s.vertex i).mem a
          · rw [hsa, Bool.false_and] at ha; exact Bool.noConfusion ha
          · rw [hsa, Bool.true_and] at ha
            have hfa : f.toFun a = (lastVertex (((SdMap f).toFun k s).vertex i)).val := of_decide_eq_true ha
            rw [← hfa]
            exact f.mono ((lastVertex (s.vertex i)).property.2 a hsa)
      dsimp [monoComp]
      congr
    congr

/-- Iterated Kan functor `Ex^m(X)`. -/
def ExIter : Nat → SSet → SSet
  | 0, X => X
  | m + 1, X => Ex (ExIter m X)

/-- Functorial action `Ex^m(f) : Ex^m(X) → Ex^m(Y)`. -/
def ExIterMap : (m : Nat) → {X Y : SSet} → SSetHom X Y → SSetHom (ExIter m X) (ExIter m Y)
  | 0, _, _, f => f
  | m + 1, _, _, f => ExMap (ExIterMap m f)

/-- Relation generating the sequential colimit `Ex^∞(X) = colim_m Ex^m(X)` at simplicial degree `n`. -/
inductive ExInfRel (X : SSet) (n : Nat) :
    (Σ m : Nat, (ExIter m X).obj n) → (Σ m : Nat, (ExIter m X).obj n) → Prop
  | step (m : Nat) (x : (ExIter m X).obj n) :
      ExInfRel X n ⟨m, x⟩ ⟨m + 1, (exUnit (ExIter m X)).toFun n x⟩

/-- Kan's functor `Ex^∞(X) = colim_m Ex^m(X)`. -/
def ExInf (X : SSet) : SSet where
  obj := fun n => Quot (ExInfRel X n)
  map := fun {m n} f =>
    Quot.lift (fun p => Quot.mk (ExInfRel X m) ⟨p.1, (ExIter p.1 X).map f p.2⟩) (by
      intro a b hab
      cases hab with
      | step k x =>
        dsimp only
        change Quot.mk (ExInfRel X m) ⟨k, (ExIter k X).map f x⟩ =
          Quot.mk (ExInfRel X m) ⟨k + 1, (Ex (ExIter k X)).map f ((exUnit (ExIter k X)).toFun n x)⟩
        rw [← (exUnit (ExIter k X)).naturality f x]
        exact Quot.sound (ExInfRel.step k ((ExIter k X).map f x)))
  map_id := fun n q => by
    induction q using Quot.ind with
    | _ p =>
      change Quot.mk (ExInfRel X n) ⟨p.1, (ExIter p.1 X).map (monoId n) p.2⟩ =
        Quot.mk (ExInfRel X n) p
      rw [(ExIter p.1 X).map_id]
  map_comp := fun {l m n} g f q => by
    induction q using Quot.ind with
    | _ p =>
      change Quot.mk (ExInfRel X l) ⟨p.1, (ExIter p.1 X).map (monoComp g f) p.2⟩ =
        Quot.mk (ExInfRel X l) ⟨p.1, (ExIter p.1 X).map f ((ExIter p.1 X).map g p.2)⟩
      rw [(ExIter p.1 X).map_comp]

/-- Functorial action `Ex^∞(f) : Ex^∞(X) → Ex^∞(Y)`. -/
def ExInfMap {X Y : SSet} (f : SSetHom X Y) : SSetHom (ExInf X) (ExInf Y) where
  toFun := fun n =>
    Quot.lift (fun p => Quot.mk (ExInfRel Y n) ⟨p.1, (ExIterMap p.1 f).toFun n p.2⟩) (by
      intro a b hab
      cases hab with
      | step k x =>
        dsimp only
        change Quot.mk (ExInfRel Y n) ⟨k, (ExIterMap k f).toFun n x⟩ =
          Quot.mk (ExInfRel Y n) ⟨k + 1, (ExMap (ExIterMap k f)).toFun n ((exUnit (ExIter k X)).toFun n x)⟩
        have hnat : (ExMap (ExIterMap k f)).toFun n ((exUnit (ExIter k X)).toFun n x) =
            (exUnit (ExIter k Y)).toFun n ((ExIterMap k f).toFun n x) := by
          dsimp [ExMap, exUnit, ssetComp]
          have hfn : (fun r (s : NerveSimplex (SdPoset n) r) =>
              (ExIterMap k f).toFun r ((ExIter k X).map
                { toFun := fun i => (lastVertex (s.vertex i)).val,
                  mono := fun h => (lastVertex _).property.2 _ (s.mono h _ (lastVertex _).property.1) } x)) =
            (fun r (s : NerveSimplex (SdPoset n) r) =>
              (ExIter k Y).map
                { toFun := fun i => (lastVertex (s.vertex i)).val,
                  mono := fun h => (lastVertex _).property.2 _ (s.mono h _ (lastVertex _).property.1) }
                ((ExIterMap k f).toFun n x)) := by
            funext r s
            exact (ExIterMap k f).naturality _ x
          congr
        rw [hnat]
        exact Quot.sound (ExInfRel.step k ((ExIterMap k f).toFun n x)))
  naturality := fun α q => by
    induction q using Quot.ind with
    | _ p =>
      dsimp [ExInf]
      rw [(ExIterMap p.1 f).naturality]

/-- Natural unit `X → Ex^∞(X)` sending an `n`-simplex to stage `0` of the colimit. -/
def exInfUnit (X : SSet) : SSetHom X (ExInf X) where
  toFun := fun n x => Quot.mk (ExInfRel X n) ⟨0, x⟩
  naturality := fun _ _ => rfl

/-- Termwise application of `Ex^∞` to an inverse tower `F`. -/
def exInfTower (F : InvTower) : InvTower where
  obj := fun n => ExInf (F.obj n)
  proj := fun n => ExInfMap (F.proj n)

/-- The canonical comparison map `Ex^∞(lim F) → lim Ex^∞(F)` for an inverse tower `F`. -/
def exInfLimMap (F : InvTower) : SSetHom (ExInf (towerLim F)) (towerLim (exInfTower F)) where
  toFun := fun k q =>
    { val := fun n => (ExInfMap (towerLimProj F n)).toFun k q
      compat := fun n => by
        dsimp [exInfTower]
        induction q using Quot.ind with
        | _ p =>
          change Quot.mk (ExInfRel (F.obj n) k)
              ⟨p.1, (ExIterMap p.1 (F.proj n)).toFun k
                ((ExIterMap p.1 (towerLimProj F (n + 1))).toFun k p.2)⟩ =
            Quot.mk (ExInfRel (F.obj n) k)
              ⟨p.1, (ExIterMap p.1 (towerLimProj F n)).toFun k p.2⟩
          have hiter : ∀ (m r : Nat) (x : (ExIter m (towerLim F)).obj r),
              (ExIterMap m (F.proj n)).toFun r ((ExIterMap m (towerLimProj F (n + 1))).toFun r x) =
                (ExIterMap m (towerLimProj F n)).toFun r x := by
            intro m
            induction m with
            | zero => intro r x; exact x.compat n
            | succ m ih =>
              intro r φ
              cases φ with | mk tf nat =>
                dsimp [ExIterMap, ExMap, ssetComp]
                have hfn : (fun a s => (ExIterMap m (F.proj n)).toFun a
                    ((ExIterMap m (towerLimProj F (n + 1))).toFun a (tf a s))) =
                  (fun a s => (ExIterMap m (towerLimProj F n)).toFun a (tf a s)) := by
                  funext a s
                  exact ih a (tf a s)
                congr
          rw [hiter p.1 k p.2] }
  naturality := fun α q => by
    dsimp [towerLim]
    congr
    funext n
    exact (ExInfMap (towerLimProj F n)).naturality α q

/-- Elementary 1-simplex adjacency relation on 0-simplices of `X`: `u` and `v` are connected by a
1-simplex `e` (`d₁ e = u` and `d₀ e = v`). -/
def EdgeRel (X : SSet) (u v : X.obj 0) : Prop :=
  ∃ e : X.obj 1,
    X.map (faceMono ⟨1, by decide⟩) e = u ∧
    X.map (faceMono ⟨0, by decide⟩) e = v

/-- The set of connected components `π₀(X)` of a simplicial set `X`. -/
def Pi0 (X : SSet) : Type := Quot (EdgeRel X)

/-- Induced map `π₀(f) : π₀(X) → π₀(Y)` of a simplicial map `f : X → Y`. -/
def pi0Map {X Y : SSet} (f : SSetHom X Y) : Pi0 X → Pi0 Y :=
  Quot.lift (fun u => Quot.mk (EdgeRel Y) (f.toFun 0 u)) (by
    intro u v ⟨e, hu, hv⟩
    exact Quot.sound ⟨f.toFun 1 e, by rw [← f.naturality, hu], by rw [← f.naturality, hv]⟩)

/-- A simplicial map induces a bijection on `π₀` (a necessary condition for being a weak homotopy
equivalence). -/
def IsPi0Bijection {X Y : SSet} (f : SSetHom X Y) : Prop :=
  (∀ a b : Pi0 X, pi0Map f a = pi0Map f b → a = b) ∧
  (∀ y : Pi0 Y, ∃ x : Pi0 X, pi0Map f x = y)

/--
Main theorem resolving MathOverflow 326029:

1. **Counterexample to both questions (even for finite posets)**: There exists an injectively
   fibrant inverse tower `F : ℕᵒᵖ → SSet` (in the Joyal model structure) such that:
   - every `F(n)` is isomorphic to the nerve of a finite poset,
   - `π₀(lim Ex^∞(F))` is a singleton (so `lim Ex^∞(F)` is path-connected),
   - yet `Ex^∞(lim F) → lim Ex^∞(F)` fails to be injective on `π₀` (specifically, two distinct
     connected components in `π₀(Ex^∞(lim F))` are identified), hence is NOT a weak homotopy
     equivalence.
2. **General `π₀`-invariance of `Ex^∞`**: For every simplicial set `X`, `X → Ex^∞(X)` induces a
   bijection on `π₀`.
3. **Positive finite/constant-tower contrast**: For any constant tower at the nerve of a poset `P`,
   the tower is injectively fibrant and `Ex^∞(lim F) → lim Ex^∞(F)` DOES induce a bijection on `π₀`.
-/
theorem main :
    (∃ F : InvTower,
      IsInjectivelyFibrantTower F ∧
      (∀ n : Nat, ∃ P : FinPoset, Nonempty (SSetIso (F.obj n) (nerve P.toPoset))) ∧
      (∃ c₀ : Pi0 (towerLim (exInfTower F)), ∀ c : Pi0 (towerLim (exInfTower F)), c = c₀) ∧
      (∃ u v : Pi0 (ExInf (towerLim F)),
        u ≠ v ∧ pi0Map (exInfLimMap F) u = pi0Map (exInfLimMap F) v) ∧
      ¬ IsPi0Bijection (exInfLimMap F)) ∧
    (∀ X : SSet, IsPi0Bijection (exInfUnit X)) ∧
    (∀ P : Poset,
      IsInjectivelyFibrantTower (constTower (nerve P)) ∧
      IsPi0Bijection (exInfLimMap (constTower (nerve P)))) := by
  sorry

end OMA.S_mo_326029
