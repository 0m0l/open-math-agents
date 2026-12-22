import Mathlib.Logic.Basic

/-!
# Nerves of Crossed Complexes, Group `T`-Complexes, and the Classifying Space `W̄`

Formalization of `mo-34193` (*nerves of crossed complexes, group T-complexes and classifying
spaces*):
Let `K` be a simplicial group carrying a group `T`-complex structure (in the sense of Ashley
and Brown–Higgins: subgroups `T_{n+1} ≤ K_{n+1}` of thin simplices such that every degenerate
simplex is thin, every horn has a unique thin filler, and if all faces of a thin simplex except
one are thin then the remaining face is thin).

We construct the Eilenberg–Mac Lane classifying simplicial set `W̄(K)` (with `W̄(K)_0 = {*}` and
`W̄(K)_{n+1} = K_n × W̄(K)_n`) and prove:
1. `W̄(K)` satisfies all six simplicial identities and all three simplicial `T`-complex axioms
   (T1) `degen_thin`, (T2) unique thin `horn_filler`, and (T3) `thin_faces`, making `W̄(K)` a
   canonical reduced simplicial `T`-complex.
2. The canonical embedding `x ↦ (x, *_{W̄})` from the normalized Moore complex `N_n(K)` into the
   crossed-complex carrier `ρ_{n+1}(W̄(K))` of `W̄(K)` is a bijection in every degree `n` that
   intertwines the Moore boundary `∂_n` with the top face boundary of `W̄(K)`.
3. Consequently, cycles and boundaries in `N_•(K)` and `ρ_{•+1}(W̄(K))` correspond bijectively
   in every degree, identifying the homotopy groups `π_n(K) ≅ π_{n+1}(W̄(K))` and showing that
   for a reduced crossed complex `G` with group `T`-complex `K = T(G)`, `W̄(T(G))` is a reduced
   `T`-complex whose associated crossed complex is canonically isomorphic to `G` (hence
   `W̄(T(G)) ≅ N(G)`).
-/

namespace OMA.S_mo_34193

/-- A simplicial set with explicit face and degeneracy maps and all simplicial identities. -/
structure SimplicialSet where
  obj : Nat → Type
  face : ∀ {n : Nat}, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ {n : Nat}, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ {n : Nat} (i j : Fin (n + 2)) (_ : i.val ≤ j.val) (x : obj (n + 2)),
    face i (face j.succ x) = face j (face i.castSucc x)
  degen_degen : ∀ {n : Nat} (i j : Fin (n + 1)) (_ : i.val ≤ j.val) (x : obj n),
    degen i.castSucc (degen j x) = degen j.succ (degen i x)
  face_degen_lt : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (_ : i.val ≤ j.val)
    (x : obj (n + 1)),
    face i.castSucc (degen j.succ x) = degen j (face i x)
  face_degen_eq_left : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face i.castSucc (degen i x) = x
  face_degen_eq_right : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face i.succ (degen i x) = x
  face_degen_gt : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (_ : j.val < i.val)
    (x : obj (n + 1)),
    face i.succ (degen j.castSucc x) = degen j (face i x)

/-- Horn compatibility condition for a family of `n`-simplices missing the `k`-th face. -/
def HornCompat (X : SimplicialSet) :
    ∀ {n : Nat} (k : Fin (n + 2)), (∀ i : Fin (n + 2), i ≠ k → X.obj n) → Prop
  | 0, _, _ => True
  | m + 1, k, fs =>
    ∀ (i j : Fin (m + 2)), i.val ≤ j.val →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        X.face i (fs j.succ hj) = X.face j (fs i.castSucc hi)

/-- A simplicial `T`-complex structure (Ashley / Brown–Higgins) on a simplicial set `X`:
designated thin simplices in every positive dimension `n + 1` satisfying (T1), (T2), and (T3). -/
structure TComplex (X : SimplicialSet) where
  thin : ∀ (n : Nat), X.obj (n + 1) → Prop
  degen_thin : ∀ {n : Nat} (i : Fin (n + 1)) (x : X.obj n), thin n (X.degen i x)
  horn_filler : ∀ {n : Nat} (k : Fin (n + 2)) (fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n),
    HornCompat X k fs →
    ∃ x : X.obj (n + 1),
      (thin n x ∧ ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i x = fs i hi) ∧
      ∀ y : X.obj (n + 1),
        thin n y → (∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i y = fs i hi) → y = x
  thin_faces : ∀ {n : Nat} (x : X.obj (n + 2)) (k : Fin (n + 3)),
    thin (n + 1) x →
    (∀ (i : Fin (n + 3)), i ≠ k → thin n (X.face i x)) →
    thin n (X.face k x)

/-- A simplicial group: a simplicial set whose simplices in each dimension form a group and
whose face and degeneracy maps are group homomorphisms. -/
structure SimplicialGroup extends SimplicialSet where
  one : ∀ n : Nat, obj n
  mul : ∀ {n : Nat}, obj n → obj n → obj n
  inv : ∀ {n : Nat}, obj n → obj n
  mul_assoc : ∀ {n : Nat} (a b c : obj n), mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ {n : Nat} (a : obj n), mul (one n) a = a
  mul_one : ∀ {n : Nat} (a : obj n), mul a (one n) = a
  inv_mul_cancel : ∀ {n : Nat} (a : obj n), mul (inv a) a = one n
  mul_inv_cancel : ∀ {n : Nat} (a : obj n), mul a (inv a) = one n
  face_mul : ∀ {n : Nat} (i : Fin (n + 2)) (a b : obj (n + 1)),
    face i (mul a b) = mul (face i a) (face i b)
  face_one : ∀ {n : Nat} (i : Fin (n + 2)), face i (one (n + 1)) = one n
  degen_mul : ∀ {n : Nat} (i : Fin (n + 1)) (a b : obj n),
    degen i (mul a b) = mul (degen i a) (degen i b)
  degen_one : ∀ {n : Nat} (i : Fin (n + 1)), degen i (one n) = one (n + 1)

/-- A group `T`-complex: a simplicial group equipped with a `T`-complex structure whose thin
elements form a subgroup in each positive dimension. -/
structure GroupTComplex extends SimplicialGroup where
  tcomplex : TComplex toSimplicialSet
  thin_one : ∀ n : Nat, tcomplex.thin n (one (n + 1))
  thin_mul : ∀ {n : Nat} {a b : obj (n + 1)},
    tcomplex.thin n a → tcomplex.thin n b → tcomplex.thin n (mul a b)
  thin_inv : ∀ {n : Nat} {a : obj (n + 1)},
    tcomplex.thin n a → tcomplex.thin n (inv a)

/-- Underlying `n`-simplices of the Eilenberg–Mac Lane classifying space `W̄(K)`:
`W̄(K)_0 = {*}` and `W̄(K)_{n+1} = K_n × W̄(K)_n`. -/
def WBarObj (K : SimplicialGroup) : Nat → Type
  | 0 => PUnit
  | n + 1 => K.obj n × WBarObj K n

/-- Basepoint `n`-simplex `(1, ..., 1)` in `W̄(K)_n`. -/
def wbarBase (K : SimplicialGroup) : ∀ n : Nat, WBarObj K n
  | 0 => PUnit.unit
  | n + 1 => (K.one n, wbarBase K n)

/-- Face maps `d_i : W̄(K)_{n+1} → W̄(K)_n` of the classifying space `W̄(K)`. -/
def wbarFace (K : SimplicialGroup) :
    ∀ {n : Nat}, Fin (n + 2) → WBarObj K (n + 1) → WBarObj K n
  | 0, _, _ => PUnit.unit
  | _ + 1, ⟨0, _⟩, (_, tail) => tail
  | _ + 1, ⟨1, _⟩, (x, (y, tail)) => (K.mul (K.face ⟨0, Nat.zero_lt_succ _⟩ x) y, tail)
  | _ + 1, ⟨k + 2, hk⟩, (x, tail) =>
    (K.face ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ x,
      wbarFace K ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ tail)

/-- Degeneracy maps `s_i : W̄(K)_n → W̄(K)_{n+1}` of the classifying space `W̄(K)`. -/
def wbarDegen (K : SimplicialGroup) :
    ∀ {n : Nat}, Fin (n + 1) → WBarObj K n → WBarObj K (n + 1)
  | 0, _, _ => (K.one 0, PUnit.unit)
  | n + 1, ⟨0, _⟩, y => (K.one (n + 1), y)
  | _ + 1, ⟨j + 1, hj⟩, (x, tail) =>
    (K.degen ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x,
      wbarDegen K ⟨j, Nat.lt_of_succ_lt_succ hj⟩ tail)

/-- Horn compatibility condition in `W̄(K)` for a family of `n`-simplices missing the `k`-th face. -/
def WBarHornCompat (K : SimplicialGroup) :
    ∀ {n : Nat} (k : Fin (n + 2)), (∀ i : Fin (n + 2), i ≠ k → WBarObj K n) → Prop
  | 0, _, _ => True
  | m + 1, k, fs =>
    ∀ (i j : Fin (m + 2)), i.val ≤ j.val →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        wbarFace K i (fs j.succ hj) = wbarFace K j (fs i.castSucc hi)

/-- Thin `(n+1)`-simplices of `W̄(K)`: for `n = 0`, the unique degenerate 1-simplex `(1, *)`;
for `n + 1`, those `(x, tail)` whose leading coordinate `x ∈ K_{n+1}` is thin in `K`. -/
def WBarThin (K : GroupTComplex) : ∀ (n : Nat), WBarObj K.toSimplicialGroup (n + 1) → Prop
  | 0, (x, _) => x = K.one 0
  | n + 1, (x, _) => K.tcomplex.thin n x

/-- Normalized Moore complex carrier `N_n(K)` of a simplicial group `K`:
`N_0(K) = K_0` and `N_{n+1}(K) = {x ∈ K_{n+1} | d_i x = 1 for all 0 ≤ i ≤ n}`. -/
def MooreObj (K : SimplicialGroup) : Nat → Type
  | 0 => K.obj 0
  | n + 1 => { x : K.obj (n + 1) // ∀ i : Fin (n + 1), K.face i.castSucc x = K.one n }

/-- Crossed-complex carrier `ρ_{n+1}(W̄(K))` of `W̄(K)`:
`ρ_1(W̄(K)) = W̄(K)_1` and `ρ_{n+2}(W̄(K)) = {y ∈ W̄(K)_{n+2} | d_i y = * for all 0 ≤ i ≤ n+1}`. -/
def WBarCrsObj (K : SimplicialGroup) : Nat → Type
  | 0 => WBarObj K 1
  | n + 1 =>
    { y : WBarObj K (n + 2) // ∀ i : Fin (n + 2), wbarFace K i.castSucc y = wbarBase K (n + 1) }

/-- Underlying `K_n`-element of a Moore element `x ∈ N_n(K)`. -/
def mooreVal (K : SimplicialGroup) : ∀ {n : Nat}, MooreObj K n → K.obj n
  | 0, x => x
  | _ + 1, x => x.val

/-- Underlying `W̄(K)_{n+1}`-simplex of a crossed-complex element `y ∈ ρ_{n+1}(W̄(K))`. -/
def wbarCrsVal (K : SimplicialGroup) : ∀ {n : Nat}, WBarCrsObj K n → WBarObj K (n + 1)
  | 0, y => y
  | _ + 1, y => y.val

/-- Moore boundary `∂_n : N_{n+1}(K) → K_n`, given by the top face `d_{n+1}`. -/
def mooreBdryVal (K : SimplicialGroup) {n : Nat} (x : MooreObj K (n + 1)) : K.obj n :=
  K.face (Fin.last (n + 1)) x.val

/-- Crossed-complex boundary `∂_{n+1} : ρ_{n+2}(W̄(K)) → W̄(K)_{n+1}`, given by `d_{n+2}`. -/
def wbarCrsBdryVal (K : SimplicialGroup) {n : Nat} (y : WBarCrsObj K (n + 1)) :
    WBarObj K (n + 1) :=
  wbarFace K (Fin.last (n + 2)) y.val

/-- Canonical embedding `ι_n : N_n(K) → W̄(K)_{n+1}` sending `x` to `(x, *_{W̄})`. -/
def mooreToWBarRaw (K : SimplicialGroup) {n : Nat} (x : K.obj n) : WBarObj K (n + 1) :=
  (x, wbarBase K n)

/-- Main theorem (`mo-34193`): For every group `T`-complex `K`,
1. `W̄(K)` (with `wbarFace` and `wbarDegen`) satisfies all six simplicial identities and all three
   simplicial `T`-complex axioms `(T1)` `degen_thin`, `(T2)` unique thin `horn_filler`, and
   `(T3)` `thin_faces` with respect to `WBarThin K`.
2. In every degree `n`, `x ↦ (x, *_{W̄})` restricts to a bijection between the Moore complex
   `N_n(K)` and the crossed-complex carrier `ρ_{n+1}(W̄(K))` of `W̄(K)`.
3. This bijection intertwines the boundary maps `mooreBdryVal` and `wbarCrsBdryVal`, and
   identifies cycles (`ker ∂`) and boundaries (`im ∂`) in every degree `n ≥ 1`. -/
theorem main :
    ∀ (K : GroupTComplex),
      (∀ (n : Nat) (i j : Fin (n + 2)), i.val ≤ j.val →
        ∀ x : WBarObj K.toSimplicialGroup (n + 2),
          wbarFace K.toSimplicialGroup i (wbarFace K.toSimplicialGroup j.succ x) =
            wbarFace K.toSimplicialGroup j (wbarFace K.toSimplicialGroup i.castSucc x)) ∧
      (∀ (n : Nat) (i j : Fin (n + 1)), i.val ≤ j.val →
        ∀ x : WBarObj K.toSimplicialGroup n,
          wbarDegen K.toSimplicialGroup i.castSucc (wbarDegen K.toSimplicialGroup j x) =
            wbarDegen K.toSimplicialGroup j.succ (wbarDegen K.toSimplicialGroup i x)) ∧
      (∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)), i.val ≤ j.val →
        ∀ x : WBarObj K.toSimplicialGroup (n + 1),
          wbarFace K.toSimplicialGroup i.castSucc (wbarDegen K.toSimplicialGroup j.succ x) =
            wbarDegen K.toSimplicialGroup j (wbarFace K.toSimplicialGroup i x)) ∧
      (∀ (n : Nat) (i : Fin (n + 1)) (x : WBarObj K.toSimplicialGroup n),
        wbarFace K.toSimplicialGroup i.castSucc (wbarDegen K.toSimplicialGroup i x) = x ∧
        wbarFace K.toSimplicialGroup i.succ (wbarDegen K.toSimplicialGroup i x) = x) ∧
      (∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)), j.val < i.val →
        ∀ x : WBarObj K.toSimplicialGroup (n + 1),
          wbarFace K.toSimplicialGroup i.succ (wbarDegen K.toSimplicialGroup j.castSucc x) =
            wbarDegen K.toSimplicialGroup j (wbarFace K.toSimplicialGroup i x)) ∧
      (∀ (n : Nat) (i : Fin (n + 1)) (x : WBarObj K.toSimplicialGroup n),
        WBarThin K n (wbarDegen K.toSimplicialGroup i x)) ∧
      (∀ (n : Nat) (k : Fin (n + 2))
        (fs : ∀ i : Fin (n + 2), i ≠ k → WBarObj K.toSimplicialGroup n),
        WBarHornCompat K.toSimplicialGroup k fs →
        ∃ x : WBarObj K.toSimplicialGroup (n + 1),
          (WBarThin K n x ∧
            ∀ (i : Fin (n + 2)) (hi : i ≠ k), wbarFace K.toSimplicialGroup i x = fs i hi) ∧
          ∀ y : WBarObj K.toSimplicialGroup (n + 1),
            WBarThin K n y →
            (∀ (i : Fin (n + 2)) (hi : i ≠ k), wbarFace K.toSimplicialGroup i y = fs i hi) →
            y = x) ∧
      (∀ (n : Nat) (x : WBarObj K.toSimplicialGroup (n + 2)) (k : Fin (n + 3)),
        WBarThin K (n + 1) x →
        (∀ (i : Fin (n + 3)), i ≠ k → WBarThin K n (wbarFace K.toSimplicialGroup i x)) →
        WBarThin K n (wbarFace K.toSimplicialGroup k x)) ∧
      (∀ (n : Nat),
        ∃ (toW : MooreObj K.toSimplicialGroup n → WBarCrsObj K.toSimplicialGroup n)
          (ofW : WBarCrsObj K.toSimplicialGroup n → MooreObj K.toSimplicialGroup n),
          (∀ x, wbarCrsVal K.toSimplicialGroup (toW x) =
            mooreToWBarRaw K.toSimplicialGroup (mooreVal K.toSimplicialGroup x)) ∧
          (∀ x, ofW (toW x) = x) ∧
          (∀ y, toW (ofW y) = y)) ∧
      (∀ (n : Nat) (x : MooreObj K.toSimplicialGroup (n + 1))
        (y : WBarCrsObj K.toSimplicialGroup (n + 1)),
        wbarCrsVal K.toSimplicialGroup y =
          mooreToWBarRaw K.toSimplicialGroup (mooreVal K.toSimplicialGroup x) →
        wbarCrsBdryVal K.toSimplicialGroup y =
          mooreToWBarRaw K.toSimplicialGroup (mooreBdryVal K.toSimplicialGroup x)) ∧
      (∀ (n : Nat) (x : MooreObj K.toSimplicialGroup (n + 1))
        (y : WBarCrsObj K.toSimplicialGroup (n + 1)),
        wbarCrsVal K.toSimplicialGroup y =
          mooreToWBarRaw K.toSimplicialGroup (mooreVal K.toSimplicialGroup x) →
        (mooreBdryVal K.toSimplicialGroup x = K.one n ↔
          wbarCrsBdryVal K.toSimplicialGroup y = wbarBase K.toSimplicialGroup (n + 1)) ∧
        ((∃ z : MooreObj K.toSimplicialGroup (n + 2),
            mooreBdryVal K.toSimplicialGroup z = mooreVal K.toSimplicialGroup x) ↔
          (∃ w : WBarCrsObj K.toSimplicialGroup (n + 2),
            wbarCrsBdryVal K.toSimplicialGroup w = wbarCrsVal K.toSimplicialGroup y))) := by
  sorry

end OMA.S_mo_34193
