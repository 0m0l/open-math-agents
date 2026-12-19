import Mathlib.Logic.Basic

/-!
# MathOverflow 142539: Normalised Cochain Complex, Totalisation, and Cosimplicial Simplicial Modules

We formalize all three questions of MathOverflow 142539 from first principles
over the simplex category Delta:

1. **Question 1 (Dual Dold-Kan / Cochains vs. Totalisation)**:
   For any cosimplicial abelian group A^bullet, the totalisation
   Tot(A) = Hom_Delta(N_*(Delta^bullet), A^bullet) with respect to the cosimplicial
   normalised chain complex [m] |-> N_*(Delta^m) is canonically isomorphic as a
   cochain complex to the normalised (dual Moore) cochain complex N^*(A) with
   N^k(A) = \bigcap_{j=0}^{k-1} ker(s^j) and alternating coface differential d^k.
   Moreover, d^{k+1} o d^k = 0.

2. **Question 2 (Cosimplicial Simplicial Modules: Order of Normalisation)**:
   For any cosimplicial simplicial abelian group M^bullet_bullet, applying
   simplicial Moore normalisation N_* first and cosimplicial normalisation N^*
   second produces the exact same bicomplex (canonically isomorphic in every
   bidegree, commuting with both differentials) as applying N^* first and N_*
   second. Both differentials preserve double normalisation, square to zero, and
   commute (yielding a well-defined total complex independent of order).

3. **Question 3 (Chains on Totalisation vs. Totalisation of Chains)**:
   (a) For any cosimplicial set X^bullet and any cosimplicial abelian group A^bullet
       equipped with a cosimplicial map iota : X^bullet -> A^bullet, every element of
       Tot(X^bullet) maps canonically to a 0-cocycle in N^0(A^bullet) ~= Tot^0(A^bullet).
   (b) However, the comparison map Z[Tot(X^bullet)] -> Tot(Z[X^bullet]) is not in
       general a degreewise isomorphism: there exists a cosimplicial set X^bullet
       with levelwise free cosimplicial abelian group Z[X^bullet] (characterized by
       the universal property of free abelian groups) such that Tot(X^bullet) is a
       singleton while N^1(Z[X^bullet]) ~= Tot^1(Z[X^bullet]) is nonzero.
-/

namespace OMA.S_mo_142539

/-! ### 1. The Simplex Category Delta -/

/-- A morphism [m] -> [n] in the simplex category Delta: a monotone map Fin (m+1) -> Fin (n+1). -/
structure DeltaHom (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ a b : Fin (m + 1), a.val ≤ b.val → (fn a).val ≤ (fn b).val

/-- Identity morphism in Delta. -/
def DeltaHom.id (n : Nat) : DeltaHom n n where
  fn := fun i => i
  mono := fun _ _ h => h

/-- Composition of morphisms in Delta. -/
def DeltaHom.comp {l m n : Nat} (g : DeltaHom m n) (f : DeltaHom l m) : DeltaHom l n where
  fn := fun i => g.fn (f.fn i)
  mono := fun a b h => g.mono (f.fn a) (f.fn b) (f.mono a b h)

/-- The i-th coface map delta^i : [n] -> [n+1], omitting index i. -/
def coface (n : Nat) (i : Fin (n + 2)) : DeltaHom n (n + 1) where
  fn := fun j =>
    if h : j.val < i.val then
      ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  mono := fun a b hab => by
    split <;> split <;> simp <;> omega

/-- The j-th codegeneracy map sigma^j : [n+1] -> [n], collapsing j and j+1. -/
def codegen (n : Nat) (j : Fin (n + 1)) : DeltaHom (n + 1) n where
  fn := fun i =>
    if h : i.val ≤ j.val then
      ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩
    else
      ⟨i.val - 1, by omega⟩
  mono := fun a b hab => by
    split <;> split <;> simp <;> omega

/-- A morphism alpha : [k] -> [m] in Delta is degenerate iff it collapses two adjacent vertices
    (equivalently, factors through some codegeneracy sigma^i : [k] -> [k-1]). -/
def IsDegenerate {k m : Nat} (α : DeltaHom k m) : Prop :=
  ∃ i : Fin k,
    α.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = α.fn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-! ### 2. Abelian Groups and Alternating Sums -/

/-- An abelian group with explicit operations. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  neg_add_cancel : ∀ a : Carrier, add (neg a) a = zero

/-- Universal property of the free abelian group on a type S with insertion iota : S -> G. -/
def IsFreeAbOn (S : Type) (G : AbGroup) (ι : S → G.Carrier) : Prop :=
  ∀ (H : AbGroup) (f : S → H.Carrier),
    ∃ φ : G.Carrier → H.Carrier,
      (∀ x y : G.Carrier, φ (G.add x y) = H.add (φ x) (φ y)) ∧
      (∀ s : S, φ (ι s) = f s) ∧
      (∀ ψ : G.Carrier → H.Carrier,
        (∀ x y : G.Carrier, ψ (G.add x y) = H.add (ψ x) (ψ y)) →
        (∀ s : S, ψ (ι s) = f s) →
        ∀ x : G.Carrier, ψ x = φ x)

/-- Alternating sign (-1)^i applied to an element of an abelian group. -/
def altSign (G : AbGroup) (i : Nat) (x : G.Carrier) : G.Carrier :=
  if i % 2 = 0 then x else G.neg x

/-- Finite sum over Fin n in an abelian group. -/
def finSum (G : AbGroup) : (n : Nat) → (Fin n → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | k + 1, f =>
    G.add (finSum G k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨k, Nat.lt_succ_self k⟩)

/-- Alternating finite sum sum_{i=0}^{n-1} (-1)^i f(i). -/
def altSum (G : AbGroup) (n : Nat) (f : Fin n → G.Carrier) : G.Carrier :=
  finSum G n (fun i => altSign G i.val (f i))

/-! ### 3. Cosimplicial Abelian Groups, Normalised Cochains, and Totalisation (Question 1) -/

/-- A cosimplicial abelian group: a functor Delta -> Ab. -/
structure CosimplicialAb where
  obj : Nat → AbGroup
  map : {m n : Nat} → DeltaHom m n → (obj m).Carrier → (obj n).Carrier
  map_zero : ∀ {m n : Nat} (α : DeltaHom m n), map α (obj m).zero = (obj n).zero
  map_add : ∀ {m n : Nat} (α : DeltaHom m n) (x y : (obj m).Carrier),
    map α ((obj m).add x y) = (obj n).add (map α x) (map α y)
  map_id : ∀ (n : Nat) (x : (obj n).Carrier), map (DeltaHom.id n) x = x
  map_comp : ∀ {l m n : Nat} (γ : DeltaHom m n) (α : DeltaHom l m) (x : (obj l).Carrier),
    map (DeltaHom.comp γ α) x = map γ (map α x)

/-- Membership in the normalised (dual Moore) cochain complex N^k(A) = \bigcap_{j<k} ker(s^j). -/
def IsNormalisedCochain (A : CosimplicialAb) : (k : Nat) → (A.obj k).Carrier → Prop
  | 0, _ => True
  | k + 1, a => ∀ j : Fin (k + 1), A.map (codegen k j) a = (A.obj k).zero

/-- The degree-k group of the normalised cochain complex N^*(A). -/
abbrev NormCochain (A : CosimplicialAb) (k : Nat) : Type :=
  { a : (A.obj k).Carrier // IsNormalisedCochain A k a }

/-- The alternating coface differential d^k : A^k -> A^{k+1}. -/
def cochainDiff (A : CosimplicialAb) (k : Nat) (a : (A.obj k).Carrier) : (A.obj (k + 1)).Carrier :=
  altSum (A.obj (k + 1)) (k + 2) (fun i => A.map (coface k i) a)

/-- A degree-k element of the totalisation Tot(A) = Hom_Delta(N_*(Delta^bullet), A^bullet):
    a natural family of maps Delta([k], [m]) -> A^m vanishing on degenerate k-simplices. -/
structure TotCochain (A : CosimplicialAb) (k : Nat) where
  eval : (m : Nat) → DeltaHom k m → (A.obj m).Carrier
  vanish_degen : ∀ (m : Nat) (α : DeltaHom k m), IsDegenerate α → eval m α = (A.obj m).zero
  natural : ∀ {m m' : Nat} (γ : DeltaHom m m') (α : DeltaHom k m),
    eval m' (DeltaHom.comp γ α) = A.map γ (eval m α)

/-- Pointwise evaluation formula for the differential on Tot(A) induced by boundary on N_*(Delta^bullet). -/
def totDiffEval (A : CosimplicialAb) {k : Nat} (Φ : TotCochain A k)
    (m : Nat) (α : DeltaHom (k + 1) m) : (A.obj m).Carrier :=
  altSum (A.obj m) (k + 2) (fun i => Φ.eval m (DeltaHom.comp α (coface k i)))

/-! ### 4. Cosimplicial Simplicial Abelian Groups (Question 2) -/

/-- A cosimplicial simplicial abelian group: a bifunctor Delta x Delta^op -> Ab. -/
structure CosimpSimpAb where
  obj : Nat → Nat → AbGroup
  cmap : {p p' q : Nat} → DeltaHom p p' → (obj p q).Carrier → (obj p' q).Carrier
  smap : {p q q' : Nat} → DeltaHom q' q → (obj p q).Carrier → (obj p q').Carrier
  cmap_zero : ∀ {p p' q : Nat} (α : DeltaHom p p'), cmap α (obj p q).zero = (obj p' q).zero
  cmap_add : ∀ {p p' q : Nat} (α : DeltaHom p p') (x y : (obj p q).Carrier),
    cmap α ((obj p q).add x y) = (obj p' q).add (cmap α x) (cmap α y)
  cmap_id : ∀ (p q : Nat) (x : (obj p q).Carrier), cmap (DeltaHom.id p) x = x
  cmap_comp : ∀ {p0 p1 p2 q : Nat} (γ : DeltaHom p1 p2) (α : DeltaHom p0 p1) (x : (obj p0 q).Carrier),
    cmap (DeltaHom.comp γ α) x = cmap γ (cmap α x)
  smap_zero : ∀ {p q q' : Nat} (β : DeltaHom q' q), smap β (obj p q).zero = (obj p q').zero
  smap_add : ∀ {p q q' : Nat} (β : DeltaHom q' q) (x y : (obj p q).Carrier),
    smap β ((obj p q).add x y) = (obj p q').add (smap β x) (smap β y)
  smap_id : ∀ (p q : Nat) (x : (obj p q).Carrier), smap (DeltaHom.id q) x = x
  smap_comp : ∀ {p q0 q1 q2 : Nat} (β2 : DeltaHom q1 q2) (β1 : DeltaHom q0 q1) (x : (obj p q2).Carrier),
    smap (DeltaHom.comp β2 β1) x = smap β1 (smap β2 x)
  cmap_smap : ∀ {p p' q q' : Nat} (α : DeltaHom p p') (β : DeltaHom q' q) (x : (obj p q).Carrier),
    cmap α (smap β x) = smap β (cmap α x)

/-- Horizontal (cosimplicial) normalisation N^p in bidegree (p, q). -/
def IsHorizNorm (M : CosimpSimpAb) : (p q : Nat) → (M.obj p q).Carrier → Prop
  | 0, _, _ => True
  | p + 1, q, x => ∀ j : Fin (p + 1), M.cmap (codegen p j) x = (M.obj p q).zero

/-- Vertical (simplicial Moore) normalisation N_q = \bigcap_{i=1}^q ker(d_i) in bidegree (p, q). -/
def IsVertNorm (M : CosimpSimpAb) : (p q : Nat) → (M.obj p q).Carrier → Prop
  | _, 0, _ => True
  | p, q + 1, x =>
    ∀ i : Fin (q + 1),
      M.smap (coface q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) x = (M.obj p q).zero

/-- Horizontal (cosimplicial) differential d_h : M^p_q -> M^{p+1}_q. -/
def hDiff (M : CosimpSimpAb) (p q : Nat) (x : (M.obj p q).Carrier) : (M.obj (p + 1) q).Carrier :=
  altSum (M.obj (p + 1) q) (p + 2) (fun i => M.cmap (coface p i) x)

/-- Vertical (simplicial Moore) differential d_v = d_0 : M^p_{q+1} -> M^p_q. -/
def vDiff (M : CosimpSimpAb) (p q : Nat) (x : (M.obj p (q + 1)).Carrier) : (M.obj p q).Carrier :=
  M.smap (coface q ⟨0, Nat.zero_lt_succ (q + 1)⟩) x

/-! ### 5. Cosimplicial Sets and Totalisation (Question 3) -/

/-- A cosimplicial set: a functor Delta -> Type. -/
structure CosimplicialSet where
  obj : Nat → Type
  map : {m n : Nat} → DeltaHom m n → obj m → obj n
  map_id : ∀ (n : Nat) (x : obj n), map (DeltaHom.id n) x = x
  map_comp : ∀ {l m n : Nat} (γ : DeltaHom m n) (α : DeltaHom l m) (x : obj l),
    map (DeltaHom.comp γ α) x = map γ (map α x)

/-- Totalisation of a discrete cosimplicial set: cosimplicial maps from the terminal cosimplicial set. -/
structure TotSet (X : CosimplicialSet) where
  val : (n : Nat) → X.obj n
  natural : ∀ {m n : Nat} (α : DeltaHom m n), X.map α (val m) = val n

/-! ### Main Theorem Answering Questions 1, 2, and 3 of MO 142539 -/

theorem main :
    -- (Q1) Dual Dold-Kan: For every cosimplicial abelian group A, N^*(A) is a cochain complex
    --      (cochainDiff preserves normalisation and squares to 0), Tot(A) is a cochain complex
    --      (totDiffEval preserves degeneracy vanishing and naturality), and evaluation at id_[k]
    --      induces a canonical additive cochain isomorphism Tot(A) ~= N^*(A).
    (∀ (A : CosimplicialAb),
      (∀ k a, IsNormalisedCochain A k a → IsNormalisedCochain A (k + 1) (cochainDiff A k a)) ∧
      (∀ k a, cochainDiff A (k + 1) (cochainDiff A k a) = (A.obj (k + 2)).zero) ∧
      (∀ k (Φ : TotCochain A k),
        (∀ m α, IsDegenerate α → totDiffEval A Φ m α = (A.obj m).zero) ∧
        (∀ m m' (γ : DeltaHom m m') (α : DeltaHom (k + 1) m),
          totDiffEval A Φ m' (DeltaHom.comp γ α) = A.map γ (totDiffEval A Φ m α))) ∧
      (∀ k,
        ∃ (toNorm : TotCochain A k → NormCochain A k)
          (ofNorm : NormCochain A k → TotCochain A k),
          (∀ Φ, ofNorm (toNorm Φ) = Φ) ∧
          (∀ a, toNorm (ofNorm a) = a) ∧
          (∀ Φ, (toNorm Φ).val = Φ.eval k (DeltaHom.id k)) ∧
          (∀ (a b : NormCochain A k) (ab : NormCochain A k),
            ab.val = (A.obj k).add a.val b.val →
            ∀ m α, (ofNorm ab).eval m α = (A.obj m).add ((ofNorm a).eval m α) ((ofNorm b).eval m α)) ∧
          (∀ Φ, totDiffEval A Φ (k + 1) (DeltaHom.id (k + 1)) =
                cochainDiff A k (toNorm Φ).val))) ∧
    -- (Q2) Cosimplicial simplicial abelian groups: the two orders of applying simplicial Moore
    --      normalisation N_* and cosimplicial normalisation N^* yield canonically isomorphic
    --      bicomplexes whose horizontal and vertical differentials preserve double normalisation,
    --      square to zero, and commute.
    (∀ (M : CosimpSimpAb),
      (∀ p q,
        ∃ (f : { x : (M.obj p q).Carrier // IsVertNorm M p q x ∧ IsHorizNorm M p q x } →
               { x : (M.obj p q).Carrier // IsHorizNorm M p q x ∧ IsVertNorm M p q x })
          (g : { x : (M.obj p q).Carrier // IsHorizNorm M p q x ∧ IsVertNorm M p q x } →
               { x : (M.obj p q).Carrier // IsVertNorm M p q x ∧ IsHorizNorm M p q x }),
          (∀ u, g (f u) = u) ∧ (∀ v, f (g v) = v) ∧ (∀ u, (f u).val = u.val)) ∧
      (∀ p q x, IsHorizNorm M p q x → IsVertNorm M p q x →
        IsHorizNorm M (p + 1) q (hDiff M p q x) ∧ IsVertNorm M (p + 1) q (hDiff M p q x)) ∧
      (∀ p q x, IsHorizNorm M p (q + 1) x → IsVertNorm M p (q + 1) x →
        IsHorizNorm M p q (vDiff M p q x) ∧ IsVertNorm M p q (vDiff M p q x)) ∧
      (∀ p q x, hDiff M (p + 1) q (hDiff M p q x) = (M.obj (p + 2) q).zero) ∧
      (∀ p q x, IsVertNorm M p (q + 2) x →
        vDiff M p q (vDiff M p (q + 1) x) = (M.obj p q).zero) ∧
      (∀ p q x,
        hDiff M p q (vDiff M p q x) = vDiff M (p + 1) q (hDiff M p (q + 1) x))) ∧
    -- (Q3) Comparison map and non-isomorphism for cosimplicial spaces:
    --      (a) Any cosimplicial map X -> A sends Tot(X) into 0-cocycles of N^*(A) ~= Tot(A).
    --      (b) There exists a cosimplicial set X with levelwise free cosimplicial abelian group
    --          Z[X] such that Tot(X) is a singleton, whereas N^1(Z[X]) ~= Tot^1(Z[X]) is nonzero.
    ((∀ (X : CosimplicialSet) (A : CosimplicialAb)
        (ι : ∀ n, X.obj n → (A.obj n).Carrier),
        (∀ m n (α : DeltaHom m n) x, ι n (X.map α x) = A.map α (ι m x)) →
        ∀ t : TotSet X, cochainDiff A 0 (ι 0 (t.val 0)) = (A.obj 1).zero) ∧
     (∃ (X : CosimplicialSet) (ZX : CosimplicialAb)
        (ι : ∀ n, X.obj n → (ZX.obj n).Carrier),
        (∀ m n (α : DeltaHom m n) x, ι n (X.map α x) = ZX.map α (ι m x)) ∧
        (∀ n, IsFreeAbOn (X.obj n) (ZX.obj n) (ι n)) ∧
        (∃ t0 : TotSet X, ∀ t : TotSet X, t = t0) ∧
        (∃ c : NormCochain ZX 1, c.val ≠ (ZX.obj 1).zero))) := by
  sorry

end OMA.S_mo_142539
