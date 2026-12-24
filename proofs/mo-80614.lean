import OMAStatements.S_mo_80614
import Mathlib.Init

/-!
# Complete Constructive Proof for MO-80614 (Completion of n-Fold Segal Spaces)

First-principles proof of all four parts (within standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
of the main theorem.
-/

open OMA.S_mo_80614

/-! ### 1. Core Extensionality, Simplex Maps, and Coordinate-Cast Lemmas -/

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i : Fin (m + 1), (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      funext i
      exact Fin.ext (h i)

private theorem multiSSetHom_ext {n : Nat} {A B : MultiSSet n} {f g : MultiSSetHom n A B}
    (h : ∀ v x, f.toFun v x = g.toFun v x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      funext v x
      exact h v x

private theorem nFoldSSpaceHom_ext {n : Nat} {A B : NFoldSSpace n} {f g : NFoldSSpaceHom n A B}
    (h : ∀ v q x, f.toFun v q x = g.toFun v q x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      funext v q x
      exact h v q x

private theorem sSetHom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ q x, f.toFun q x = g.toFun q x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      funext q x
      exact h q x

private theorem isoProbe_ext {n : Nat} {X : NFoldSSpace n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    {P Q : IsoProbe X v i q} (h : ∀ m α, P.atDeg m α = Q.atDeg m α) : P = Q := by
  cases P with
  | mk a ha =>
    cases Q with
    | mk b hb =>
      congr 1
      funext m α
      exact h m α

private theorem spineTuple_ext {n : Nat} {X : NFoldSSpace n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    {t1 t2 : SpineTuple X v i q} (h : ∀ k, t1.edge k = t2.edge k) : t1 = t2 := by
  cases t1 with
  | mk e1 hc1 =>
    cases t2 with
    | mk e2 hc2 =>
      congr 1
      funext k
      exact h k

private def constSimplexMap (m n : Nat) (a : Fin (n + 1)) : SimplexMap m n where
  toFun := fun _ => a
  mono := fun _ _ _ => Nat.le_refl a.val

private def endpointsMap (d : Nat) : SimplexMap 1 d where
  toFun := fun t => if t.val = 0 then ⟨0, Nat.zero_lt_succ d⟩ else ⟨d, Nat.lt_succ_self d⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def edge2Map0 : SimplexMap 1 2 where
  toFun := fun t => if t.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def edge2Map1 : SimplexMap 1 2 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def edge2Map2 : SimplexMap 1 2 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def s0Map1 : SimplexMap 2 1 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else if t.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    match i, hi, j, hj with
    | 0, _, 0, _ => exact Nat.le_refl 0
    | 0, _, 1, _ => exact Nat.le_refl 0
    | 0, _, 2, _ => exact Nat.zero_le 1
    | 1, _, 1, _ => exact Nat.le_refl 0
    | 1, _, 2, _ => exact Nat.zero_le 1
    | 2, _, 2, _ => exact Nat.le_refl 1

private def s1Map1 : SimplexMap 2 1 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def face3To2A : SimplexMap 2 3 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else if t.val = 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    match i, hi, j, hj with
    | 0, _, 0, _ => exact Nat.le_refl 0
    | 0, _, 1, _ => exact Nat.zero_le 1
    | 0, _, 2, _ => exact Nat.zero_le 2
    | 1, _, 1, _ => exact Nat.le_refl 1
    | 1, _, 2, _ => exact Nat.le_succ 1
    | 2, _, 2, _ => exact Nat.le_refl 2

private def face3To2B : SimplexMap 2 3 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else if t.val = 1 then ⟨2, by omega⟩ else ⟨3, by omega⟩
  mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    match i, hi, j, hj with
    | 0, _, 0, _ => exact Nat.le_refl 0
    | 0, _, 1, _ => exact Nat.zero_le 2
    | 0, _, 2, _ => exact Nat.zero_le 3
    | 1, _, 1, _ => exact Nat.le_refl 2
    | 1, _, 2, _ => exact Nat.le_succ 2
    | 2, _, 2, _ => exact Nat.le_refl 3

private def face3To2C : SimplexMap 2 3 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else if t.val = 1 then ⟨1, by omega⟩ else ⟨3, by omega⟩
  mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    match i, hi, j, hj with
    | 0, _, 0, _ => exact Nat.le_refl 0
    | 0, _, 1, _ => exact Nat.zero_le 1
    | 0, _, 2, _ => exact Nat.zero_le 3
    | 1, _, 1, _ => exact Nat.le_refl 1
    | 1, _, 2, _ => exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
    | 2, _, 2, _ => exact Nat.le_refl 3

private def face3To2D : SimplexMap 2 3 where
  toFun := fun t => if t.val = 0 then ⟨1, by omega⟩ else if t.val = 1 then ⟨2, by omega⟩ else ⟨3, by omega⟩
  mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    match i, hi, j, hj with
    | 0, _, 0, _ => exact Nat.le_refl 1
    | 0, _, 1, _ => exact Nat.le_succ 1
    | 0, _, 2, _ => exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
    | 1, _, 1, _ => exact Nat.le_refl 2
    | 1, _, 2, _ => exact Nat.le_succ 2
    | 2, _, 2, _ => exact Nat.le_refl 3

private def edgeMap1 (n : Nat) (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) : SimplexMap 1 n where
  toFun := fun t => if t.val = 0 then ⟨a, by omega⟩ else ⟨b, by omega⟩
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def triMap2 (n : Nat) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n) :
    SimplexMap 2 n where
  toFun := fun t =>
    if t.val = 0 then ⟨a, by omega⟩
    else if t.val = 1 then ⟨b, by omega⟩
    else ⟨c, by omega⟩
  mono := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    match i, hi, j, hj with
    | 0, _, 0, _ => exact Nat.le_refl a
    | 0, _, 1, _ => exact hab
    | 0, _, 2, _ => exact Nat.le_trans hab hbc
    | 1, _, 1, _ => exact Nat.le_refl b
    | 1, _, 2, _ => exact hbc
    | 2, _, 2, _ => exact Nat.le_refl c

private theorem updateDim_self {n : Nat} (v : Fin n → Nat) (i : Fin n) (k : Nat) :
    updateDim v i k i = k := by
  simp only [updateDim, ↓reduceIte]

private theorem updateDim_ne {n : Nat} (v : Fin n → Nat) {i j : Fin n} (hji : j ≠ i) (k : Nat) :
    updateDim v i k j = v j := by
  simp only [updateDim, hji, ↓reduceIte]

private theorem updateDim_same {n : Nat} (v : Fin n → Nat) (i : Fin n) (k : Nat)
    (hk : v i = k) : updateDim v i k = v := by
  funext j
  by_cases hji : j = i
  · subst hji; simp only [updateDim, ↓reduceIte, hk]
  · simp only [updateDim, hji, ↓reduceIte]

private theorem updateDim_updateDim {n : Nat} (v : Fin n → Nat) (i : Fin n) (a b : Nat) :
    updateDim (updateDim v i a) i b = updateDim v i b := by
  funext j
  by_cases hji : j = i
  · subst hji; simp only [updateDim, ↓reduceIte]
  · simp only [updateDim, hji, ↓reduceIte]

private theorem castSimplexMap_toFun {a b c d : Nat} (h1 : a = c) (h2 : b = d)
    (f : SimplexMap c d) (t : Fin (a + 1)) :
    ((h1.symm ▸ (h2.symm ▸ f) : SimplexMap a b).toFun t).val =
      (f.toFun ⟨t.val, by omega⟩).val := by
  subst h1; subst h2; rfl

private theorem castSimplexMap_left {a b c : Nat} (h1 : a = c)
    (f : SimplexMap c b) (t : Fin (a + 1)) :
    ((h1.symm ▸ f : SimplexMap a b).toFun t).val = (f.toFun ⟨t.val, by omega⟩).val := by
  subst h1; rfl

private theorem castSimplexMap_right {a b d : Nat} (h2 : b = d)
    (f : SimplexMap a d) (t : Fin (a + 1)) :
    ((h2.symm ▸ f : SimplexMap a b).toFun t).val = (f.toFun t).val := by
  subst h2; rfl

private theorem castSimplexMap_id {a b : Nat} (h : a = b) (t : Fin (a + 1)) :
    ((h ▸ SimplexMap.id b : SimplexMap a b).toFun t).val = t.val := by
  subst h; rfl

private theorem singleDirMapBetween_self_val {n : Nat} (v : Fin n → Nat) (i : Fin n)
    {k m : Nat} (f : SimplexMap k m) (t : Fin (updateDim v i k i + 1)) :
    ((singleDirMapBetween v i f i).toFun t).val =
      (f.toFun ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (updateDim_self _ _ _))⟩).val := by
  simp only [singleDirMapBetween, ↓reduceDIte]
  exact castSimplexMap_toFun (updateDim_self v i k) (updateDim_self v i m) f t

private theorem singleDirMapBetween_ne_val {n : Nat} (v : Fin n → Nat) {i j : Fin n} (hji : j ≠ i)
    {k m : Nat} (f : SimplexMap k m) (t : Fin (updateDim v i k j + 1)) :
    ((singleDirMapBetween v i f j).toFun t).val = t.val := by
  simp only [singleDirMapBetween, hji, ↓reduceDIte]
  exact castSimplexMap_id _ t

private theorem singleDirMapFrom_self_val {n : Nat} (v : Fin n → Nat) (i : Fin n)
    {k : Nat} (f : SimplexMap k (v i)) (t : Fin (updateDim v i k i + 1)) :
    ((singleDirMapFrom v i f i).toFun t).val =
      (f.toFun ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (updateDim_self _ _ _))⟩).val := by
  simp only [singleDirMapFrom, ↓reduceDIte]
  exact castSimplexMap_left (updateDim_self v i k) f t

private theorem singleDirMapFrom_ne_val {n : Nat} (v : Fin n → Nat) {i j : Fin n} (hji : j ≠ i)
    {k : Nat} (f : SimplexMap k (v i)) (t : Fin (updateDim v i k j + 1)) :
    ((singleDirMapFrom v i f j).toFun t).val = t.val := by
  simp only [singleDirMapFrom, hji, ↓reduceDIte]
  exact castSimplexMap_id _ t

private theorem singleDirMapBetween_id {n : Nat} (v : Fin n → Nat) (i : Fin n) (k : Nat) :
    singleDirMapBetween v i (SimplexMap.id k) = fun j => SimplexMap.id (updateDim v i k j) := by
  funext j
  by_cases hji : j = i
  · subst hji
    apply simplexMap_ext; intro t
    exact singleDirMapBetween_self_val v j (SimplexMap.id k) t
  · apply simplexMap_ext; intro t
    exact singleDirMapBetween_ne_val v hji (SimplexMap.id k) t

private theorem singleDirMapBetween_comp {n : Nat} (v : Fin n → Nat) (i : Fin n)
    {k m r : Nat} (f : SimplexMap m r) (g : SimplexMap k m) :
    (fun j => SimplexMap.comp (singleDirMapBetween v i f j) (singleDirMapBetween v i g j)) =
      singleDirMapBetween v i (SimplexMap.comp f g) := by
  funext j
  by_cases hji : j = i
  · subst hji
    apply simplexMap_ext; intro t
    change ((singleDirMapBetween v j f j).toFun ((singleDirMapBetween v j g j).toFun t)).val = _
    rw [singleDirMapBetween_self_val v j f, singleDirMapBetween_self_val v j (SimplexMap.comp f g)]
    exact congrArg (fun x => (f.toFun x).val) (Fin.ext (singleDirMapBetween_self_val v j g t))
  · apply simplexMap_ext; intro t
    change ((singleDirMapBetween v i f j).toFun ((singleDirMapBetween v i g j).toFun t)).val = _
    rw [singleDirMapBetween_ne_val v hji, singleDirMapBetween_ne_val v hji,
        singleDirMapBetween_ne_val v hji]

private theorem singleDirMapFrom_comp_between {n : Nat} (v : Fin n → Nat) (i : Fin n)
    {k m : Nat} (f : SimplexMap m (v i)) (g : SimplexMap k m) :
    (fun j => SimplexMap.comp (singleDirMapFrom v i f j) (singleDirMapBetween v i g j)) =
      singleDirMapFrom v i (SimplexMap.comp f g) := by
  funext j
  by_cases hji : j = i
  · subst hji
    apply simplexMap_ext; intro t
    change ((singleDirMapFrom v j f j).toFun ((singleDirMapBetween v j g j).toFun t)).val = _
    rw [singleDirMapFrom_self_val v j f, singleDirMapFrom_self_val v j (SimplexMap.comp f g)]
    exact congrArg (fun x => (f.toFun x).val) (Fin.ext (singleDirMapBetween_self_val v j g t))
  · apply simplexMap_ext; intro t
    change ((singleDirMapFrom v i f j).toFun ((singleDirMapBetween v i g j).toFun t)).val = _
    rw [singleDirMapFrom_ne_val v hji, singleDirMapBetween_ne_val v hji,
        singleDirMapFrom_ne_val v hji]

private theorem singleDirMapBetween_updateDim {n : Nat} (v : Fin n → Nat) (i : Fin n)
    {k m : Nat} (a : Nat) (f : SimplexMap k m) :
    (updateDim_updateDim v i a k ▸ (updateDim_updateDim v i a m ▸
      singleDirMapBetween (updateDim v i a) i f) :
      ∀ j, SimplexMap (updateDim v i k j) (updateDim v i m j)) =
      singleDirMapBetween v i f := by
  have h : ∀ (w1 w2 : Fin n → Nat) (h1 : w1 = updateDim v i k) (h2 : w2 = updateDim v i m)
      (M : ∀ j, SimplexMap (w1 j) (w2 j)),
      (∀ j t, ((M j).toFun t).val = ((singleDirMapBetween v i f j).toFun ⟨t.val, by rw [← h1]; exact t.isLt⟩).val) →
      (h1 ▸ (h2 ▸ M) : ∀ j, SimplexMap (updateDim v i k j) (updateDim v i m j)) =
        singleDirMapBetween v i f := by
    intro w1 w2 h1 h2 M hM
    subst h1; subst h2
    funext j
    exact simplexMap_ext (fun t => hM j t)
  apply h
  intro j t
  by_cases hji : j = i
  · subst hji
    rw [singleDirMapBetween_self_val, singleDirMapBetween_self_val]
  · rw [singleDirMapBetween_ne_val _ hji, singleDirMapBetween_ne_val _ hji]

private theorem singleDirMapFrom_updateDim {n : Nat} (v : Fin n → Nat) (i : Fin n)
    {k m : Nat} (f : SimplexMap k m) :
    (updateDim_updateDim v i m k ▸
      singleDirMapFrom (updateDim v i m) i ((updateDim_self v i m).symm ▸ f) :
      ∀ j, SimplexMap (updateDim v i k j) (updateDim v i m j)) =
      singleDirMapBetween v i f := by
  have h : ∀ (w1 : Fin n → Nat) (h1 : w1 = updateDim v i k)
      (M : ∀ j, SimplexMap (w1 j) (updateDim v i m j)),
      (∀ j t, ((M j).toFun t).val = ((singleDirMapBetween v i f j).toFun ⟨t.val, by rw [← h1]; exact t.isLt⟩).val) →
      (h1 ▸ M : ∀ j, SimplexMap (updateDim v i k j) (updateDim v i m j)) =
        singleDirMapBetween v i f := by
    intro w1 h1 M hM
    subst h1
    funext j
    exact simplexMap_ext (fun t => hM j t)
  apply h
  intro j t
  by_cases hji : j = i
  · subst hji
    rw [singleDirMapFrom_self_val, singleDirMapBetween_self_val,
        castSimplexMap_right (updateDim_self v j m)]
  · rw [singleDirMapFrom_ne_val _ hji, singleDirMapBetween_ne_val _ hji]

private def constHomotopy {A B : SSet} (f : SSetHom A B) : SimplicialHomotopy f f where
  homotopy := fun q _ x => f.toFun q x
  nat := fun θ _ x => f.nat θ x
  at0 := fun _ _ => rfl
  at1 := fun _ _ => rfl

private theorem homotopy_eq_of_const_target {A B : SSet} {h1 h2 : SSetHom A B}
    (hB : ∀ {q' q : Nat} (θ : SimplexMap q' q) (y : B.obj q),
      B.map θ y = B.map (degen0Map q') (B.map (constSimplexMap 0 q ⟨0, Nat.zero_lt_succ q⟩) y))
    (H : SimplicialHomotopy h1 h2) (x : A.obj 0) :
    h1.toFun 0 x = h2.toFun 0 x := by
  have h0 : H.homotopy 0 (SimplexMap.comp (SimplexMap.id 1) face1Map)
      (A.map face1Map (A.map (degen0Map 1) x)) =
      B.map face1Map (H.homotopy 1 (SimplexMap.id 1) (A.map (degen0Map 1) x)) :=
    H.nat face1Map (SimplexMap.id 1) (A.map (degen0Map 1) x)
  have h1' : H.homotopy 0 (SimplexMap.comp (SimplexMap.id 1) face0Map)
      (A.map face0Map (A.map (degen0Map 1) x)) =
      B.map face0Map (H.homotopy 1 (SimplexMap.id 1) (A.map (degen0Map 1) x)) :=
    H.nat face0Map (SimplexMap.id 1) (A.map (degen0Map 1) x)
  have hid0 : SimplexMap.comp (degen0Map 1) face1Map = SimplexMap.id 0 := by
    apply simplexMap_ext; intro ⟨t, ht⟩; omega
  have hid1 : SimplexMap.comp (degen0Map 1) face0Map = SimplexMap.id 0 := by
    apply simplexMap_ext; intro ⟨t, ht⟩; omega
  have hf0 : SimplexMap.comp (SimplexMap.id 1) face1Map = constDelta1 false 0 := by
    apply simplexMap_ext; intro ⟨t, ht⟩; rfl
  have hf1 : SimplexMap.comp (SimplexMap.id 1) face0Map = constDelta1 true 0 := by
    apply simplexMap_ext; intro ⟨t, ht⟩; rfl
  rw [← A.map_comp, hid0, A.map_id, hf0, H.at0] at h0
  rw [← A.map_comp, hid1, A.map_id, hf1, H.at1] at h1'
  rw [h0, h1', hB face1Map, hB face0Map]

/-! ### 2. Part 1A: RezkComp X Is Complete in Every Direction i -/

private theorem rezkComp_isCompleteAt {n : Nat} (X : MultiSSet n) (i : Fin n) :
    IsCompleteAtSpace (RezkComp X) i := by
  intro v
  let A := spaceAt (RezkComp X) (updateDim v i 0)
  let B := isoMapSpace (RezkComp X) v i
  let f := constIsoProbe (RezkComp X) v i
  let g : SSetHom B A :=
    { toFun := fun _ P => P.atDeg 0 (fun _ => false)
      nat := fun _ _ => rfl }
  refine ⟨g, ?_, ?_⟩
  · have hgf : SSetHom.comp g f = SSetHom.id A := by
      apply sSetHom_ext; intro q x
      change (RezkComp X).map (singleDirMapBetween v i (degen0Map 0)) (SimplexMap.id q) x = x
      have hdegen : degen0Map 0 = SimplexMap.id 0 := by
        apply simplexMap_ext; intro ⟨t, ht⟩; omega
      rw [hdegen, singleDirMapBetween_id]
      exact (RezkComp X).map_id x
    rw [hgf]
    exact ⟨constHomotopy (SSetHom.id A)⟩
  · let mkPrism := fun (w : Fin n → Nat) (q : Nat) (m : Nat)
        (p : (rezkPrism (updateDim v i m) q).obj w) =>
      (fun j : Fin n =>
        if hji : j = i then
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i (w i) j = w i).symm ▸
            (hji.symm ▸ SimplexMap.id (w i)),
           (p j).2)
        else
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i (w i) j = updateDim v i m j).symm ▸
            (p j).1,
           (p j).2) : (rezkPrism (updateDim v i (w i)) q).obj w)
    let mkAlpha := fun {m q : Nat} (ε : SimplexMap q 1) (α : Fin (m + 1) → Bool)
        (w : Fin n → Nat) (p : (rezkPrism (updateDim v i m) q).obj w) =>
      (fun t : Fin (w i + 1) =>
        α ⟨((p i).1.toFun t).val, by
          exact Nat.lt_of_lt_of_eq ((p i).1.toFun t).isLt (congrArg (· + 1) (updateDim_self v i m))⟩ && ((ε.toFun ((p i).2 t)).val == 1) : Fin (w i + 1) → Bool)
    refine ⟨{
      homotopy := fun q ε P =>
        { atDeg := fun m α =>
            { toFun := fun w p =>
                (P.atDeg (w i) (mkAlpha ε α w p)).toFun w (mkPrism w q m p)
              nat := fun {w w'} h p => by
                have h1 := (P.atDeg (w i) (mkAlpha ε α w p)).nat h (mkPrism w q m p)
                have h2 := P.nat (h i) (mkAlpha ε α w p)
                have hα : (fun t => mkAlpha ε α w p ((h i).toFun t)) =
                    mkAlpha ε α w' ((rezkPrism (updateDim v i m) q).map h p) := by
                  funext t; rfl
                rw [hα] at h2
                have h3 := congrArg (fun (ψ : MultiSSetHom n _ X) =>
                  ψ.toFun w' (mkPrism w' q m ((rezkPrism (updateDim v i m) q).map h p))) h2
                change (P.atDeg (w' i) (mkAlpha ε α w' ((rezkPrism (updateDim v i m) q).map h p))).toFun w' _ =
                  X.map h ((P.atDeg (w i) (mkAlpha ε α w p)).toFun w (mkPrism w q m p))
                rw [h3, ← h1]
                change (P.atDeg (w i) (mkAlpha ε α w p)).toFun w' _ =
                  (P.atDeg (w i) (mkAlpha ε α w p)).toFun w' _
                congr 1
                funext j
                by_cases hji : j = i
                · subst hji
                  simp only [mkPrism, rezkPrism, ↓reduceDIte]
                  refine Prod.ext ?_ rfl
                  apply simplexMap_ext; intro t
                  change ((singleDirMapBetween v j (h j) j).toFun ((_ : SimplexMap _ _).toFun t)).val =
                    ((_ : SimplexMap _ _).toFun ((h j).toFun t)).val
                  rw [singleDirMapBetween_self_val, castSimplexMap_right (updateDim_self v j (w j))]
                  exact congrArg (fun x => ((h j).toFun x).val)
                    (Fin.ext (castSimplexMap_right (updateDim_self v j (w' j)) (SimplexMap.id (w' j)) t))
                · simp only [mkPrism, rezkPrism, hji, ↓reduceDIte]
                  refine Prod.ext ?_ rfl
                  apply simplexMap_ext; intro t
                  change ((singleDirMapBetween v i (h i) j).toFun ((_ : SimplexMap _ _).toFun t)).val =
                    ((_ : SimplexMap _ _).toFun ((h j).toFun t)).val
                  rw [singleDirMapBetween_ne_val v hji,
                      castSimplexMap_right (by simp only [updateDim, hji, ↓reduceIte]),
                      castSimplexMap_right (by simp only [updateDim, hji, ↓reduceIte])]
                  rfl }
          nat := fun {m' m} s α => by
            apply multiSSetHom_ext; intro w p
            have hα : mkAlpha ε (fun t => α (s.toFun t)) w p =
                mkAlpha ε α w (fun j => (SimplexMap.comp (singleDirMapBetween v i s j) (p j).1, (p j).2)) := by
              funext t
              simp only [mkAlpha]
              congr 2
              apply Fin.ext
              exact (singleDirMapBetween_self_val v i s ((p i).1.toFun t)).symm
            have hp : mkPrism w q m' p =
                mkPrism w q m (fun j => (SimplexMap.comp (singleDirMapBetween v i s j) (p j).1, (p j).2)) := by
              funext j
              by_cases hji : j = i
              · subst hji; simp only [mkPrism, ↓reduceDIte]
              · simp only [mkPrism, hji, ↓reduceDIte]
                refine Prod.ext ?_ rfl
                apply simplexMap_ext; intro t
                rw [castSimplexMap_right (by simp only [updateDim, hji, ↓reduceIte]),
                    castSimplexMap_right (by simp only [updateDim, hji, ↓reduceIte])]
                change ((p j).1.toFun t).val = ((singleDirMapBetween v i s j).toFun ((p j).1.toFun t)).val
                exact (singleDirMapBetween_ne_val v hji s ((p j).1.toFun t)).symm
            dsimp only [RezkComp, rezkPrism]
            exact (congrArg (fun a => (P.atDeg (w i) a).toFun w (mkPrism w q m' p)) hα).trans (congrArg _ hp) }
      nat := fun {q' q} θ ε P => by
        apply isoProbe_ext; intro m α
        apply multiSSetHom_ext; intro w p
        dsimp only [isoMapSpace, RezkComp, rezkPrism]
        congr 1
        funext j
        by_cases hji : j = i
        · simp only [mkPrism, hji, ↓reduceDIte]; refine Prod.ext ?_ rfl; apply simplexMap_ext; intro t; rfl
        · simp only [mkPrism, hji, ↓reduceDIte]; refine Prod.ext ?_ rfl; apply simplexMap_ext; intro t
          simp only [SimplexMap.comp, SimplexMap.id]
      at0 := fun q P => by
        apply isoProbe_ext; intro m α
        apply multiSSetHom_ext; intro w p
        have hα : mkAlpha (constDelta1 false q) α w p = fun _ => false := by
          funext t
          simp only [mkAlpha, constDelta1, Bool.false_eq_true, ↓reduceIte]
          exact Bool.and_false _
        dsimp only [isoMapSpace, constIsoProbe, SSetHom.comp]
        rw [hα]
        have hnat := P.nat (degen0Map (w i)) (fun _ => false)
        have h3 := congrArg (fun (ψ : MultiSSetHom n _ X) => ψ.toFun w (mkPrism w q m p)) hnat
        change (P.atDeg (w i) (fun _ => false)).toFun w (mkPrism w q m p) = _
        rw [h3]
        change (P.atDeg 0 (fun _ => false)).toFun w _ = (P.atDeg 0 (fun _ => false)).toFun w _
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji
          simp only [mkPrism, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro t
          change ((singleDirMapBetween v j (degen0Map (w j)) j).toFun _).val =
            ((singleDirMapBetween v j (degen0Map m) j).toFun _).val
          rw [singleDirMapBetween_self_val, singleDirMapBetween_self_val]; rfl
        · simp only [mkPrism, hji, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro t
          change ((singleDirMapBetween v i (degen0Map (w i)) j).toFun _).val =
            ((singleDirMapBetween v i (degen0Map m) j).toFun _).val
          rw [singleDirMapBetween_ne_val v hji, singleDirMapBetween_ne_val v hji,
              castSimplexMap_right (by simp only [updateDim, hji, ↓reduceIte])]
      at1 := fun q P => by
        apply isoProbe_ext; intro m α
        apply multiSSetHom_ext; intro w p
        let σi : SimplexMap (w i) m := (updateDim_self v i m) ▸ (p i).1
        have hα : mkAlpha (constDelta1 true q) α w p = fun t => α (σi.toFun t) := by
          funext t
          simp only [mkAlpha, constDelta1, ↓reduceIte, beq_self_eq_true, Bool.and_true]
          congr 1; apply Fin.ext
          have hcast : ∀ (u : Nat) (hu : u = m) (σ : SimplexMap (w i) u),
              (σ.toFun t).val = ((hu ▸ σ : SimplexMap (w i) m).toFun t).val := by
            intro u hu σ; subst hu; rfl
          exact hcast _ (updateDim_self v i m) (p i).1
        dsimp only [isoMapSpace, SSetHom.id]
        rw [hα]
        have hnat := P.nat σi α
        have h3 := congrArg (fun (ψ : MultiSSetHom n _ X) => ψ.toFun w (mkPrism w q m p)) hnat
        change (P.atDeg (w i) (fun t => α (σi.toFun t))).toFun w (mkPrism w q m p) = (P.atDeg m α).toFun w p
        rw [h3]
        change (P.atDeg m α).toFun w _ = (P.atDeg m α).toFun w p
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji
          simp only [mkPrism, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro t
          change ((singleDirMapBetween v j σi j).toFun _).val = ((p j).1.toFun t).val
          rw [singleDirMapBetween_self_val]
          have hcast : ∀ (u : Nat) (hu : u = m) (σ : SimplexMap (w j) u) (t' : Fin (w j + 1)),
              ((hu ▸ σ : SimplexMap (w j) m).toFun t').val = (σ.toFun t').val := by
            intro u hu σ t'; subst hu; rfl
          rw [hcast _ (updateDim_self v j m) (p j).1]
          congr 1; congr 1; apply Fin.ext
          exact castSimplexMap_right (updateDim_self v j (w j)) (SimplexMap.id (w j)) t
        · simp only [mkPrism, hji, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro t
          change ((singleDirMapBetween v i σi j).toFun _).val = ((p j).1.toFun t).val
          rw [singleDirMapBetween_ne_val v hji,
              castSimplexMap_right (by simp only [updateDim, hji, ↓reduceIte])] }⟩

/-! ### 3. Category Structure in Direction `i` of a Strict n-Fold Segal Set -/

private def segD0 {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n)
    (e : X.obj (updateDim w i 1)) : X.obj (updateDim w i 0) :=
  X.map (singleDirMapBetween w i face0Map) e

private def segD1 {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n)
    (e : X.obj (updateDim w i 1)) : X.obj (updateDim w i 0) :=
  X.map (singleDirMapBetween w i face1Map) e

private def segS0 {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n)
    (x : X.obj (updateDim w i 0)) : X.obj (updateDim w i 1) :=
  X.map (singleDirMapBetween w i (degen0Map 1)) x

private theorem segD0_s0 {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n)
    (x : X.obj (updateDim w i 0)) : segD0 X w i (segS0 X w i x) = x := by
  simp only [segD0, segS0, ← X.map_comp, singleDirMapBetween_comp]
  have h : SimplexMap.comp (degen0Map 1) face0Map = SimplexMap.id 0 := by
    apply simplexMap_ext; intro ⟨t, ht⟩; omega
  rw [h, singleDirMapBetween_id, X.map_id]

private theorem segD1_s0 {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n)
    (x : X.obj (updateDim w i 0)) : segD1 X w i (segS0 X w i x) = x := by
  simp only [segD1, segS0, ← X.map_comp, singleDirMapBetween_comp]
  have h : SimplexMap.comp (degen0Map 1) face1Map = SimplexMap.id 0 := by
    apply simplexMap_ext; intro ⟨t, ht⟩; omega
  rw [h, singleDirMapBetween_id, X.map_id]

private def mkSpine2 {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 : X.obj (updateDim w i 1))
    (h : segD0 X w i e1 = segD1 X w i e2) :
    SpineTuple (constSpace X) (updateDim w i 2) i 0 where
  edge := fun k =>
    (updateDim_updateDim w i 2 1).symm ▸ (if k.val = 0 then e1 else e2)
  compat := fun k hk => by
    have h2 : updateDim w i 2 i = 2 := updateDim_self w i 2
    have hk0 : k = 0 := by omega
    subst hk0
    have hcast : ∀ (u0 u1 : Fin n → Nat) (h0 : u0 = updateDim w i 0) (h1 : u1 = updateDim w i 1)
        (M : ∀ j, SimplexMap (u0 j) (u1 j)) (x : X.obj (updateDim w i 1)),
        X.map M (h1.symm ▸ x) = h0.symm ▸ X.map (h0 ▸ (h1 ▸ M)) x := by
      intro u0 u1 h0 h1 M x; subst h0; subst h1; rfl
    change X.map (singleDirMapBetween (updateDim w i 2) i face0Map)
        ((updateDim_updateDim w i 2 1).symm ▸ e1) =
      X.map (singleDirMapBetween (updateDim w i 2) i face1Map)
        ((updateDim_updateDim w i 2 1).symm ▸ e2)
    rw [hcast _ _ (updateDim_updateDim w i 2 0) (updateDim_updateDim w i 2 1),
        hcast _ _ (updateDim_updateDim w i 2 0) (updateDim_updateDim w i 2 1),
        singleDirMapBetween_updateDim w i 2 face0Map,
        singleDirMapBetween_updateDim w i 2 face1Map]
    exact congrArg (fun y => (updateDim_updateDim w i 2 0).symm ▸ y) h

private def segComp {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 : X.obj (updateDim w i 1)) (h : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2) :
    X.obj (updateDim w i 1) :=
  X.map (singleDirMapBetween w i edge2Map1)
    (X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
      (mkSpine2 X.toMultiSSet w i e1 e2 h))

private theorem segComp_congr {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    {e1 e1' e2 e2' : X.obj (updateDim w i 1)}
    (h1 : e1 = e1') (h2 : e2 = e2')
    (hc : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2)
    (hc' : segD0 X.toMultiSSet w i e1' = segD1 X.toMultiSSet w i e2') :
    segComp X w i e1 e2 hc = segComp X w i e1' e2' hc' := by
  subst h1; subst h2; rfl

private theorem segComp_of_simplex2 {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (z : X.obj (updateDim w i 2)) :
    X.map (singleDirMapBetween w i edge2Map1) z =
      segComp X w i
        (X.map (singleDirMapBetween w i edge2Map2) z)
        (X.map (singleDirMapBetween w i edge2Map0) z)
        (by
          simp only [segD0, segD1, ← X.map_comp, singleDirMapBetween_comp]
          have h : SimplexMap.comp edge2Map2 face0Map = SimplexMap.comp edge2Map0 face1Map := by
            apply simplexMap_ext; intro ⟨t, ht⟩; rfl
          rw [h]) := by
  have hcompat : segD0 X.toMultiSSet w i (X.map (singleDirMapBetween w i edge2Map2) z) =
      segD1 X.toMultiSSet w i (X.map (singleDirMapBetween w i edge2Map0) z) := by
    simp only [segD0, segD1, ← X.map_comp, singleDirMapBetween_comp]
    have h : SimplexMap.comp edge2Map2 face0Map = SimplexMap.comp edge2Map0 face1Map := by
      apply simplexMap_ext; intro ⟨t, ht⟩; rfl
    rw [h]
  simp only [segComp]
  congr 1
  have hleft := X.segal_left_inv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2) z
  have htup : segalSpineMap (constSpace X.toMultiSSet) (updateDim w i 2) i 0 z =
      mkSpine2 X.toMultiSSet w i
        (X.map (singleDirMapBetween w i edge2Map2) z)
        (X.map (singleDirMapBetween w i edge2Map0) z) hcompat := by
    apply spineTuple_ext; intro ⟨k, hk⟩
    have h2 : updateDim w i 2 i = 2 := updateDim_self w i 2
    have hcast : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
        (M : ∀ j, SimplexMap (u1 j) (updateDim w i 2 j))
        (N : ∀ j, SimplexMap (updateDim w i 1 j) (updateDim w i 2 j)),
        (h1 ▸ M : ∀ j, SimplexMap (updateDim w i 1 j) (updateDim w i 2 j)) = N →
        X.map M z = h1.symm ▸ X.map N z := by
      intro u1 h1 M N hMN; subst h1; subst hMN; rfl
    by_cases hk0 : k = 0
    · subst hk0
      change X.map (singleDirMapFrom (updateDim w i 2) i (spineMap (updateDim w i 2 i) ⟨0, hk⟩)) z =
        (updateDim_updateDim w i 2 1).symm ▸ X.map (singleDirMapBetween w i edge2Map2) z
      apply hcast _ (updateDim_updateDim w i 2 1)
      have hsp : spineMap (updateDim w i 2 i) ⟨0, hk⟩ = (updateDim_self w i 2).symm ▸ edge2Map2 := by
        have haux : ∀ (u : Nat) (hu : u = 2) (h0 : 0 < u), spineMap u ⟨0, h0⟩ = hu.symm ▸ edge2Map2 := by
          intro u hu h0; subst hu; apply simplexMap_ext; intro ⟨t, ht⟩
          match t, ht with | 0, _ => rfl | 1, _ => rfl
        exact haux _ h2 hk
      rw [hsp]; exact singleDirMapFrom_updateDim w i edge2Map2
    · have hk1 : k = 1 := by omega
      subst hk1
      change X.map (singleDirMapFrom (updateDim w i 2) i (spineMap (updateDim w i 2 i) ⟨1, hk⟩)) z =
        (updateDim_updateDim w i 2 1).symm ▸ X.map (singleDirMapBetween w i edge2Map0) z
      apply hcast _ (updateDim_updateDim w i 2 1)
      have hsp : spineMap (updateDim w i 2 i) ⟨1, hk⟩ = (updateDim_self w i 2).symm ▸ edge2Map0 := by
        have haux : ∀ (u : Nat) (hu : u = 2) (h1 : 1 < u), spineMap u ⟨1, h1⟩ = hu.symm ▸ edge2Map0 := by
          intro u hu h1; subst hu; apply simplexMap_ext; intro ⟨t, ht⟩
          match t, ht with | 0, _ => rfl | 1, _ => rfl
        exact haux _ h2 hk
      rw [hsp]; exact singleDirMapFrom_updateDim w i edge2Map0
  rw [← htup, hleft]

private theorem segComp_edge_left {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 : X.obj (updateDim w i 1)) (h : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2) :
    X.map (singleDirMapBetween w i edge2Map2)
      (X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
        (mkSpine2 X.toMultiSSet w i e1 e2 h)) = e1 := by
  let z := X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have hright := X.segal_right_inv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have h1 := congrArg (fun t => t.edge ⟨0, by rw [updateDim_self]; omega⟩) hright
  have hcast : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
      (x : X.obj u1) (y : X.obj (updateDim w i 1)), x = h1.symm ▸ y → h1 ▸ x = y := by
    intro u1 h1 x y hxy; subst h1; exact hxy
  have h2 : (updateDim_updateDim w i 2 1) ▸
      X.map (singleDirMapFrom (updateDim w i 2) i (spineMap (updateDim w i 2 i) ⟨0, by rw [updateDim_self]; omega⟩)) z = e1 :=
    hcast _ (updateDim_updateDim w i 2 1) _ e1 h1
  refine Eq.trans ?_ h2
  have hsp : spineMap (updateDim w i 2 i) ⟨0, by rw [updateDim_self]; omega⟩ =
      (updateDim_self w i 2).symm ▸ edge2Map2 := by
    have haux : ∀ (u : Nat) (hu : u = 2) (h0 : 0 < u), spineMap u ⟨0, h0⟩ = hu.symm ▸ edge2Map2 := by
      intro u hu h0; subst hu; apply simplexMap_ext; intro ⟨t, ht⟩
      match t, ht with | 0, _ => rfl | 1, _ => rfl
    exact haux _ (updateDim_self w i 2) _
  rw [hsp]
  have hcast2 : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
      (M : ∀ j, SimplexMap (u1 j) (updateDim w i 2 j)),
      (h1 ▸ X.map M z : X.obj (updateDim w i 1)) = X.map (h1 ▸ M) z := by
    intro u1 h1 M; subst h1; rfl
  rw [hcast2, singleDirMapFrom_updateDim w i edge2Map2]

private theorem segComp_edge_right {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 : X.obj (updateDim w i 1)) (h : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2) :
    X.map (singleDirMapBetween w i edge2Map0)
      (X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
        (mkSpine2 X.toMultiSSet w i e1 e2 h)) = e2 := by
  let z := X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have hright := X.segal_right_inv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have h1 := congrArg (fun t => t.edge ⟨1, by rw [updateDim_self]; omega⟩) hright
  have hcast : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
      (x : X.obj u1) (y : X.obj (updateDim w i 1)), x = h1.symm ▸ y → h1 ▸ x = y := by
    intro u1 h1 x y hxy; subst h1; exact hxy
  have h2 : (updateDim_updateDim w i 2 1) ▸
      X.map (singleDirMapFrom (updateDim w i 2) i (spineMap (updateDim w i 2 i) ⟨1, by rw [updateDim_self]; omega⟩)) z = e2 :=
    hcast _ (updateDim_updateDim w i 2 1) _ e2 h1
  refine Eq.trans ?_ h2
  have hsp : spineMap (updateDim w i 2 i) ⟨1, by rw [updateDim_self]; omega⟩ =
      (updateDim_self w i 2).symm ▸ edge2Map0 := by
    have haux : ∀ (u : Nat) (hu : u = 2) (h1 : 1 < u), spineMap u ⟨1, h1⟩ = hu.symm ▸ edge2Map0 := by
      intro u hu h1; subst hu; apply simplexMap_ext; intro ⟨t, ht⟩
      match t, ht with | 0, _ => rfl | 1, _ => rfl
    exact haux _ (updateDim_self w i 2) _
  rw [hsp]
  have hcast2 : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
      (M : ∀ j, SimplexMap (u1 j) (updateDim w i 2 j)),
      (h1 ▸ X.map M z : X.obj (updateDim w i 1)) = X.map (h1 ▸ M) z := by
    intro u1 h1 M; subst h1; rfl
  rw [hcast2, singleDirMapFrom_updateDim w i edge2Map0]

private theorem segComp_d0 {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 : X.obj (updateDim w i 1)) (h : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2) :
    segD0 X.toMultiSSet w i (segComp X w i e1 e2 h) = segD0 X.toMultiSSet w i e2 := by
  let z := X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have he2 : X.map (singleDirMapBetween w i edge2Map0) z = e2 := segComp_edge_right X w i e1 e2 h
  calc segD0 X.toMultiSSet w i (segComp X w i e1 e2 h)
      = X.map (singleDirMapBetween w i (SimplexMap.comp edge2Map1 face0Map)) z := by
          simp only [segD0, segComp, z, ← X.map_comp, singleDirMapBetween_comp]
    _ = X.map (singleDirMapBetween w i (SimplexMap.comp edge2Map0 face0Map)) z := by
          have hm : SimplexMap.comp edge2Map1 face0Map = SimplexMap.comp edge2Map0 face0Map := by
            apply simplexMap_ext; intro ⟨t, ht⟩; rfl
          rw [hm]
    _ = segD0 X.toMultiSSet w i e2 := by
          rw [← singleDirMapBetween_comp, X.map_comp, he2]; rfl

private theorem segComp_d1 {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 : X.obj (updateDim w i 1)) (h : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2) :
    segD1 X.toMultiSSet w i (segComp X w i e1 e2 h) = segD1 X.toMultiSSet w i e1 := by
  let z := X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have he1 : X.map (singleDirMapBetween w i edge2Map2) z = e1 := segComp_edge_left X w i e1 e2 h
  calc segD1 X.toMultiSSet w i (segComp X w i e1 e2 h)
      = X.map (singleDirMapBetween w i (SimplexMap.comp edge2Map1 face1Map)) z := by
          simp only [segD1, segComp, z, ← X.map_comp, singleDirMapBetween_comp]
    _ = X.map (singleDirMapBetween w i (SimplexMap.comp edge2Map2 face1Map)) z := by
          have hm : SimplexMap.comp edge2Map1 face1Map = SimplexMap.comp edge2Map2 face1Map := by
            apply simplexMap_ext; intro ⟨t, ht⟩; rfl
          rw [hm]
    _ = segD1 X.toMultiSSet w i e1 := by
          rw [← singleDirMapBetween_comp, X.map_comp, he1]; rfl

private theorem segComp_id_left {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e : X.obj (updateDim w i 1)) :
    segComp X w i (segS0 X.toMultiSSet w i (segD1 X.toMultiSSet w i e)) e (segD0_s0 _ _ _ _) = e := by
  let z := X.map (singleDirMapBetween w i s0Map1) e
  have h := segComp_of_simplex2 X w i z
  have h0 : X.map (singleDirMapBetween w i edge2Map1) z = e := by
    simp only [z, ← X.map_comp, singleDirMapBetween_comp]
    have hm : SimplexMap.comp s0Map1 edge2Map1 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm, singleDirMapBetween_id, X.map_id]
  have h1 : X.map (singleDirMapBetween w i edge2Map2) z = segS0 X.toMultiSSet w i (segD1 X.toMultiSSet w i e) := by
    simp only [z, segS0, segD1, ← X.map_comp, singleDirMapBetween_comp]
    have hm : SimplexMap.comp s0Map1 edge2Map2 = SimplexMap.comp face1Map (degen0Map 1) := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm]
  have h2 : X.map (singleDirMapBetween w i edge2Map0) z = e := by
    simp only [z, ← X.map_comp, singleDirMapBetween_comp]
    have hm : SimplexMap.comp s0Map1 edge2Map0 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm, singleDirMapBetween_id, X.map_id]
  exact (segComp_congr X w i h1.symm h2.symm _ _).trans (h.symm.trans h0)

private theorem segComp_id_right {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e : X.obj (updateDim w i 1)) :
    segComp X w i e (segS0 X.toMultiSSet w i (segD0 X.toMultiSSet w i e)) (segD1_s0 _ _ _ _).symm = e := by
  let z := X.map (singleDirMapBetween w i s1Map1) e
  have h := segComp_of_simplex2 X w i z
  have h0 : X.map (singleDirMapBetween w i edge2Map1) z = e := by
    simp only [z, ← X.map_comp, singleDirMapBetween_comp]
    have hm : SimplexMap.comp s1Map1 edge2Map1 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm, singleDirMapBetween_id, X.map_id]
  have h1 : X.map (singleDirMapBetween w i edge2Map2) z = e := by
    simp only [z, ← X.map_comp, singleDirMapBetween_comp]
    have hm : SimplexMap.comp s1Map1 edge2Map2 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm, singleDirMapBetween_id, X.map_id]
  have h2 : X.map (singleDirMapBetween w i edge2Map0) z = segS0 X.toMultiSSet w i (segD0 X.toMultiSSet w i e) := by
    simp only [z, segS0, segD0, ← X.map_comp, singleDirMapBetween_comp]
    have hm : SimplexMap.comp s1Map1 edge2Map0 = SimplexMap.comp face0Map (degen0Map 1) := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm]
  exact (segComp_congr X w i h1.symm h2.symm _ _).trans (h.symm.trans h0)

private theorem segComp_assoc {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (e1 e2 e3 : X.obj (updateDim w i 1))
    (h12 : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2)
    (h23 : segD0 X.toMultiSSet w i e2 = segD1 X.toMultiSSet w i e3) :
    segComp X w i (segComp X w i e1 e2 h12) e3 (by rw [segComp_d0, h23]) =
    segComp X w i e1 (segComp X w i e2 e3 h23) (by rw [segComp_d1, h12]) := by
  let t3 : SpineTuple (constSpace X.toMultiSSet) (updateDim w i 3) i 0 :=
    { edge := fun k =>
        (updateDim_updateDim w i 3 1).symm ▸
          (if k.val = 0 then e1 else if k.val = 1 then e2 else e3)
      compat := fun k hk => by
        have h3 : updateDim w i 3 i = 3 := updateDim_self w i 3
        have haux : ∀ (u0 u1 : Fin n → Nat) (h0 : u0 = updateDim w i 0) (h1 : u1 = updateDim w i 1)
            (M0 M1 : ∀ j, SimplexMap (u0 j) (u1 j)) (a b : X.obj (updateDim w i 1)),
            (h0 ▸ (h1 ▸ M0) : ∀ j, SimplexMap (updateDim w i 0 j) (updateDim w i 1 j)) =
              singleDirMapBetween w i face0Map →
            (h0 ▸ (h1 ▸ M1) : ∀ j, SimplexMap (updateDim w i 0 j) (updateDim w i 1 j)) =
              singleDirMapBetween w i face1Map →
            segD0 X.toMultiSSet w i a = segD1 X.toMultiSSet w i b →
            X.map M0 (h1.symm ▸ a) = X.map M1 (h1.symm ▸ b) := by
          intro u0 u1 h0 h1 M0 M1 a b hM0 hM1 hab
          subst h0; subst h1; subst hM0; subst hM1; exact hab
        by_cases hk0 : k = 0
        · subst hk0
          exact haux _ _ (updateDim_updateDim w i 3 0) (updateDim_updateDim w i 3 1)
            (singleDirMapBetween (updateDim w i 3) i face0Map)
            (singleDirMapBetween (updateDim w i 3) i face1Map)
            e1 e2 (singleDirMapBetween_updateDim w i 3 face0Map)
            (singleDirMapBetween_updateDim w i 3 face1Map) h12
        · have hk1 : k = 1 := by omega
          subst hk1
          exact haux _ _ (updateDim_updateDim w i 3 0) (updateDim_updateDim w i 3 1)
            (singleDirMapBetween (updateDim w i 3) i face0Map)
            (singleDirMapBetween (updateDim w i 3) i face1Map)
            e2 e3 (singleDirMapBetween_updateDim w i 3 face0Map)
            (singleDirMapBetween_updateDim w i 3 face1Map) h23 }
  let z3 := X.segalInv (updateDim w i 3) i (by rw [updateDim_self]; omega) t3
  have hright := X.segal_right_inv (updateDim w i 3) i (by rw [updateDim_self]; omega) t3
  have h_edge : ∀ (k : Nat) (hk : k < 3),
      X.map (singleDirMapBetween w i (spineMap 3 ⟨k, hk⟩)) z3 =
        (if k = 0 then e1 else if k = 1 then e2 else e3) := by
    intro k hk
    have h1 := congrArg (fun t => t.edge ⟨k, by rw [updateDim_self]; exact hk⟩) hright
    have hcast : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
        (x : X.obj u1) (y : X.obj (updateDim w i 1)), x = h1.symm ▸ y → h1 ▸ x = y := by
      intro u1 h1 x y hxy; subst h1; exact hxy
    have h2 : (updateDim_updateDim w i 3 1) ▸
        X.map (singleDirMapFrom (updateDim w i 3) i (spineMap (updateDim w i 3 i) ⟨k, by rw [updateDim_self]; exact hk⟩)) z3 =
        (if k = 0 then e1 else if k = 1 then e2 else e3) :=
      hcast _ (updateDim_updateDim w i 3 1) _ _ h1
    rw [← h2]
    have hsp : spineMap (updateDim w i 3 i) ⟨k, by rw [updateDim_self]; exact hk⟩ =
        (updateDim_self w i 3).symm ▸ spineMap 3 ⟨k, hk⟩ := by
      have haux : ∀ (u : Nat) (hu : u = 3) (hku : k < u),
          spineMap u ⟨k, hku⟩ = hu.symm ▸ spineMap 3 ⟨k, hk⟩ := by
        intro u hu hku; subst hu; rfl
      exact haux _ (updateDim_self w i 3) _
    rw [hsp]
    have hcast2 : ∀ (u1 : Fin n → Nat) (h1 : u1 = updateDim w i 1)
        (M : ∀ j, SimplexMap (u1 j) (updateDim w i 3 j)),
        (h1 ▸ X.map M z3 : X.obj (updateDim w i 1)) = X.map (h1 ▸ M) z3 := by
      intro u1 h1 M; subst h1; rfl
    rw [hcast2, singleDirMapFrom_updateDim w i (spineMap 3 ⟨k, hk⟩)]
  have he1 : X.map (singleDirMapBetween w i (spineMap 3 ⟨0, by omega⟩)) z3 = e1 := h_edge 0 (by omega)
  have he2 : X.map (singleDirMapBetween w i (spineMap 3 ⟨1, by omega⟩)) z3 = e2 := h_edge 1 (by omega)
  have he3 : X.map (singleDirMapBetween w i (spineMap 3 ⟨2, by omega⟩)) z3 = e3 := h_edge 2 (by omega)
  have h12_eq : X.map (singleDirMapBetween w i (SimplexMap.comp face3To2A edge2Map1)) z3 =
      segComp X w i e1 e2 h12 := by
    rw [← singleDirMapBetween_comp, X.map_comp, segComp_of_simplex2]
    apply segComp_congr
    · rw [← X.map_comp, singleDirMapBetween_comp]
      have hm : SimplexMap.comp face3To2A edge2Map2 = spineMap 3 ⟨0, by omega⟩ := by
        apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      rw [hm, he1]
    · rw [← X.map_comp, singleDirMapBetween_comp]
      have hm : SimplexMap.comp face3To2A edge2Map0 = spineMap 3 ⟨1, by omega⟩ := by
        apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      rw [hm, he2]
  have h23_eq : X.map (singleDirMapBetween w i (SimplexMap.comp face3To2D edge2Map1)) z3 =
      segComp X w i e2 e3 h23 := by
    rw [← singleDirMapBetween_comp, X.map_comp, segComp_of_simplex2]
    apply segComp_congr
    · rw [← X.map_comp, singleDirMapBetween_comp]
      have hm : SimplexMap.comp face3To2D edge2Map2 = spineMap 3 ⟨1, by omega⟩ := by
        apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      rw [hm, he2]
    · rw [← X.map_comp, singleDirMapBetween_comp]
      have hm : SimplexMap.comp face3To2D edge2Map0 = spineMap 3 ⟨2, by omega⟩ := by
        apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      rw [hm, he3]
  have hLHS : X.map (singleDirMapBetween w i (endpointsMap 3)) z3 =
      segComp X w i (segComp X w i e1 e2 h12) e3 (by rw [segComp_d0, h23]) := by
    have hm : endpointsMap 3 = SimplexMap.comp face3To2B edge2Map1 := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm, ← singleDirMapBetween_comp, X.map_comp, segComp_of_simplex2]
    apply segComp_congr
    · rw [← X.map_comp, singleDirMapBetween_comp, ← h12_eq]
      congr 2; apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    · rw [← X.map_comp, singleDirMapBetween_comp]
      have hm0 : SimplexMap.comp face3To2B edge2Map0 = spineMap 3 ⟨2, by omega⟩ := by
        apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      rw [hm0, he3]
  have hRHS : X.map (singleDirMapBetween w i (endpointsMap 3)) z3 =
      segComp X w i e1 (segComp X w i e2 e3 h23) (by rw [segComp_d1, h12]) := by
    have hm : endpointsMap 3 = SimplexMap.comp face3To2C edge2Map1 := by
      apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
    rw [hm, ← singleDirMapBetween_comp, X.map_comp, segComp_of_simplex2]
    apply segComp_congr
    · rw [← X.map_comp, singleDirMapBetween_comp]
      have hm2 : SimplexMap.comp face3To2C edge2Map2 = spineMap 3 ⟨0, by omega⟩ := by
        apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
      rw [hm2, he1]
    · rw [← X.map_comp, singleDirMapBetween_comp, ← h23_eq]
      congr 2; apply simplexMap_ext; intro ⟨t, ht⟩; match t, ht with | 0, _ => rfl | 1, _ => rfl
  exact hLHS.symm.trans hRHS

private def otherDirMap {n : Nat} {w w' : Fin n → Nat} (i : Fin n) (k : Nat)
    (g : ∀ j : Fin n, SimplexMap (w' j) (w j)) :
    ∀ j : Fin n, SimplexMap (updateDim w' i k j) (updateDim w i k j) :=
  fun j =>
    if hji : j = i then
      (by simp only [updateDim, hji, ↓reduceIte] : updateDim w' i k j = updateDim w i k j) ▸
        SimplexMap.id (updateDim w i k j)
    else
      (by simp only [updateDim, hji, ↓reduceIte] : updateDim w' i k j = w' j).symm ▸
      ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i k j = w j).symm ▸ g j)

private theorem otherDirMap_self_val {n : Nat} {w w' : Fin n → Nat} (i : Fin n) (k : Nat)
    (g : ∀ j, SimplexMap (w' j) (w j)) (t : Fin (updateDim w' i k i + 1)) :
    ((otherDirMap i k g i).toFun t).val = t.val := by
  simp only [otherDirMap, ↓reduceDIte]
  exact castSimplexMap_id _ t

private theorem otherDirMap_ne_val {n : Nat} {w w' : Fin n → Nat} {i j : Fin n} (hji : j ≠ i) (k : Nat)
    (g : ∀ j, SimplexMap (w' j) (w j)) (t : Fin (updateDim w' i k j + 1)) :
    ((otherDirMap i k g j).toFun t).val =
      ((g j).toFun ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (updateDim_ne w' hji k))⟩).val := by
  simp only [otherDirMap, hji, ↓reduceDIte]
  exact castSimplexMap_toFun (updateDim_ne w' hji k) (updateDim_ne w hji k) (g j) t

private theorem otherDirMap_comm_between {n : Nat} {w w' : Fin n → Nat} (i : Fin n)
    {k m : Nat} (g : ∀ j, SimplexMap (w' j) (w j)) (f : SimplexMap k m) :
    (fun j => SimplexMap.comp (otherDirMap i m g j) (singleDirMapBetween w' i f j)) =
    (fun j => SimplexMap.comp (singleDirMapBetween w i f j) (otherDirMap i k g j)) := by
  funext j
  by_cases hji : j = i
  · subst hji
    apply simplexMap_ext; intro t
    change ((otherDirMap j m g j).toFun ((singleDirMapBetween w' j f j).toFun t)).val =
      ((singleDirMapBetween w j f j).toFun ((otherDirMap j k g j).toFun t)).val
    rw [otherDirMap_self_val, singleDirMapBetween_self_val, singleDirMapBetween_self_val]
    congr 1; congr 1
    exact (Fin.ext (otherDirMap_self_val j k g t)).symm
  · apply simplexMap_ext; intro t
    change ((otherDirMap i m g j).toFun ((singleDirMapBetween w' i f j).toFun t)).val =
      ((singleDirMapBetween w i f j).toFun ((otherDirMap i k g j).toFun t)).val
    rw [otherDirMap_ne_val hji, singleDirMapBetween_ne_val w hji, otherDirMap_ne_val hji]
    congr 1; congr 1
    exact Fin.ext (singleDirMapBetween_ne_val w' hji f t)

private theorem segComp_nat_other {n : Nat} (X : StrictNFoldSegalSet n)
    {w w' : Fin n → Nat} (i : Fin n) (g : ∀ j, SimplexMap (w' j) (w j))
    (e1 e2 : X.obj (updateDim w i 1))
    (h : segD0 X.toMultiSSet w i e1 = segD1 X.toMultiSSet w i e2) :
    X.map (otherDirMap i 1 g) (segComp X w i e1 e2 h) =
    segComp X w' i (X.map (otherDirMap i 1 g) e1) (X.map (otherDirMap i 1 g) e2)
      (by
        simp only [segD0, segD1]
        rw [← X.map_comp, ← X.map_comp, otherDirMap_comm_between, otherDirMap_comm_between,
            X.map_comp, X.map_comp]
        exact congrArg (X.map (otherDirMap i 0 g)) h) := by
  let z := X.segalInv (updateDim w i 2) i (by rw [updateDim_self]; exact Nat.le_refl 2)
    (mkSpine2 X.toMultiSSet w i e1 e2 h)
  have h1 := segComp_of_simplex2 X w' i (X.map (otherDirMap i 2 g) z)
  have hL : X.map (singleDirMapBetween w' i edge2Map1) (X.map (otherDirMap i 2 g) z) =
      X.map (otherDirMap i 1 g) (segComp X w i e1 e2 h) := by
    simp only [segComp, z]
    rw [← X.map_comp, ← X.map_comp, otherDirMap_comm_between]
  rw [← hL, h1]
  apply segComp_congr
  · rw [← X.map_comp, otherDirMap_comm_between, X.map_comp, segComp_edge_left]
  · rw [← X.map_comp, otherDirMap_comm_between, X.map_comp, segComp_edge_right]

/-! ### 4. Part 1B: RezkComp Preserves the Strict n-Fold Segal Condition -/

private def mkPrismSlice {n : Nat} {v w : Fin n → Nat} {q : Nat} (i : Fin n) (m : Nat)
    (p : ∀ j : Fin n, SimplexMap (w j) (v j) × (Fin (w j + 1) → Fin (q + 1)))
    (σi : SimplexMap m 1) (βi : Fin (m + 1) → Fin (q + 1)) :
    (rezkPrism (updateDim v i 1) q).obj (updateDim w i m) :=
  fun j =>
    if hji : j = i then
      ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i m j = m).symm ▸
       ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i 1 j = 1).symm ▸ σi),
       fun t => βi ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
    else
      ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i m j = w j).symm ▸
       ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i 1 j = v j).symm ▸ (p j).1),
       fun t => (p j).2 ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)

private def segVert {n : Nat} {X : StrictNFoldSegalSet n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (hv : 2 ≤ v i) (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u : Fin (q + 1)) : X.obj (updateDim w i 0) :=
  if hlt : a < v i then
    (t.edge ⟨a, hlt⟩).toFun (updateDim w i 0) (mkPrismSlice i 0 p face1Map (fun _ => u))
  else
    (t.edge ⟨v i - 1, by omega⟩).toFun (updateDim w i 0) (mkPrismSlice i 0 p face0Map (fun _ => u))

private def segVertEdge {n : Nat} {X : StrictNFoldSegalSet n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (hv : 2 ≤ v i) (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u u' : Fin (q + 1)) : X.obj (updateDim w i 1) :=
  if hlt : a < v i then
    (t.edge ⟨a, hlt⟩).toFun (updateDim w i 1)
      (mkPrismSlice i 1 p (constDelta1 false 1) (fun s => if s.val = 0 then u else u'))
  else
    (t.edge ⟨v i - 1, by omega⟩).toFun (updateDim w i 1)
      (mkPrismSlice i 1 p (constDelta1 true 1) (fun s => if s.val = 0 then u else u'))

private def segStepEdge {n : Nat} {X : StrictNFoldSegalSet n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) : X.obj (updateDim w i 1) :=
  (t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
    (mkPrismSlice i 1 p (SimplexMap.id 1) (fun s => if s.val = 0 then u else u'))

private theorem mkPrismSlice_nat {n : Nat} {v w : Fin n → Nat} {q : Nat} (i : Fin n)
    {m' m : Nat} (p : (rezkPrism v q).obj w)
    (f : SimplexMap m' m) (σi : SimplexMap m 1) (βi : Fin (m + 1) → Fin (q + 1)) :
    (rezkPrism (updateDim v i 1) q).map (singleDirMapBetween w i f) (mkPrismSlice i m p σi βi) =
      mkPrismSlice i m' p (SimplexMap.comp σi f) (fun s => βi (f.toFun s)) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [rezkPrism, mkPrismSlice, ↓reduceDIte]
    refine Prod.ext ?_ ?_
    · apply simplexMap_ext; intro s
      change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j f j).toFun s)).val = _
      rw [castSimplexMap_toFun (updateDim_self w j m) (updateDim_self v j 1),
          castSimplexMap_toFun (updateDim_self w j m') (updateDim_self v j 1)]
      congr 1; congr 1
      exact Fin.ext (singleDirMapBetween_self_val w j f s)
    · funext s
      exact congrArg βi (Fin.ext (singleDirMapBetween_self_val w j f s))
  · simp only [rezkPrism, mkPrismSlice, hji, ↓reduceDIte]
    refine Prod.ext ?_ ?_
    · apply simplexMap_ext; intro s
      change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i f j).toFun s)).val = _
      rw [castSimplexMap_toFun (updateDim_ne w hji m) (updateDim_ne v hji 1),
          castSimplexMap_toFun (updateDim_ne w hji m') (updateDim_ne v hji 1)]
      congr 1; congr 1
      exact Fin.ext (singleDirMapBetween_ne_val w hji f s)
    · funext s
      exact congrArg (p j).2 (Fin.ext (singleDirMapBetween_ne_val w hji f s))

private theorem segVertEdge_compat_pred {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    (t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
      (mkPrismSlice i 1 p (constDelta1 true 1) (fun s => if s.val = 0 then u else u')) =
      segVertEdge hv t w p (k + 1) (by omega) u u' := by
  by_cases hk1 : k + 1 < v i
  · simp only [segVertEdge, hk1, ↓reduceDIte]
    let p0 : (rezkPrism (updateDim v i 0) q).obj (updateDim w i 1) := fun j =>
      if hji : j = i then
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 1 j = 1).symm ▸
         ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i 0 j = 0).symm ▸ degen0Map 1),
         fun s => if s.val = 0 then u else u')
      else
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 1 j = w j).symm ▸
         ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i 0 j = v j).symm ▸ (p j).1),
         fun s => (p j).2 ⟨s.val, by have := s.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
    have hc := congrArg (fun (ψ : MultiSSetHom n _ X.toMultiSSet) => ψ.toFun (updateDim w i 1) p0) (t.compat k hk1)
    have hL : (fun j => (SimplexMap.comp (singleDirMapBetween v i face0Map j) (p0 j).1, (p0 j).2)) =
        mkPrismSlice i 1 p (constDelta1 true 1) (fun s => if s.val = 0 then u else u') := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [p0, mkPrismSlice, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        change ((singleDirMapBetween v j face0Map j).toFun _).val = _
        rw [singleDirMapBetween_self_val, castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1)]
        rfl
      · simp only [p0, mkPrismSlice, hji, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        change ((singleDirMapBetween v i face0Map j).toFun _).val = _
        rw [singleDirMapBetween_ne_val v hji,
            castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 0),
            castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 1)]
    have hR : (fun j => (SimplexMap.comp (singleDirMapBetween v i face1Map j) (p0 j).1, (p0 j).2)) =
        mkPrismSlice i 1 p (constDelta1 false 1) (fun s => if s.val = 0 then u else u') := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [p0, mkPrismSlice, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        change ((singleDirMapBetween v j face1Map j).toFun _).val = _
        rw [singleDirMapBetween_self_val, castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1)]
        rfl
      · simp only [p0, mkPrismSlice, hji, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        change ((singleDirMapBetween v i face1Map j).toFun _).val = _
        rw [singleDirMapBetween_ne_val v hji,
            castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 0),
            castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 1)]
    change (t.edge ⟨k, hk⟩).toFun (updateDim w i 1) _ = (t.edge ⟨k + 1, hk1⟩).toFun (updateDim w i 1) _
    rw [← hL, ← hR]
    exact hc
  · have hkeq : k = v i - 1 := by omega
    simp only [segVertEdge, hk1, ↓reduceDIte]
    subst hkeq; rfl

private theorem segVert_compat_pred {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u : Fin (q + 1)) :
    (t.edge ⟨k, hk⟩).toFun (updateDim w i 0) (mkPrismSlice i 0 p face0Map (fun _ => u)) =
      segVert hv t w p (k + 1) (by omega) u := by
  have h := congrArg (segD1 X.toMultiSSet w i) (segVertEdge_compat_pred hv t w p k hk u u)
  have hf1 : SimplexMap.comp (constDelta1 true 1) face1Map = face0Map := by
    apply simplexMap_ext; intro ⟨s, hs⟩; rfl
  have hf2 : SimplexMap.comp (constDelta1 false 1) face1Map = face1Map := by
    apply simplexMap_ext; intro ⟨s, hs⟩; rfl
  have hβ : (fun s : Fin 1 => if (face1Map.toFun s).val = 0 then u else u) = fun _ => u := by
    funext s; simp only [face1Map, ↓reduceIte]
  have hL : segD1 X.toMultiSSet w i ((t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
      (mkPrismSlice i 1 p (constDelta1 true 1) (fun s => if s.val = 0 then u else u))) =
      (t.edge ⟨k, hk⟩).toFun (updateDim w i 0) (mkPrismSlice i 0 p face0Map (fun _ => u)) := by
    change X.map (singleDirMapBetween w i face1Map) ((t.edge ⟨k, hk⟩).toFun (updateDim w i 1) _) = _
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat, hf1, hβ]
  rw [hL] at h
  rw [h]
  by_cases hk1 : k + 1 < v i
  · simp only [segVertEdge, segVert, hk1, ↓reduceDIte]
    change X.map (singleDirMapBetween w i face1Map) ((t.edge ⟨k + 1, hk1⟩).toFun (updateDim w i 1) _) = _
    rw [← (t.edge ⟨k + 1, hk1⟩).nat, mkPrismSlice_nat, hf2, hβ]
  · simp only [segVertEdge, segVert, hk1, ↓reduceDIte]
    change X.map (singleDirMapBetween w i face1Map) ((t.edge ⟨v i - 1, by omega⟩).toFun (updateDim w i 1) _) = _
    rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat, hf1, hβ]

private theorem segVertEdge_d1 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u u' : Fin (q + 1)) :
    segD1 X.toMultiSSet w i (segVertEdge hv t w p a ha u u') = segVert hv t w p a ha u := by
  have hβ : (fun s : Fin 1 => if (face1Map.toFun s).val = 0 then u else u') = fun _ => u := by
    funext s; simp only [face1Map, ↓reduceIte]
  by_cases hlt : a < v i
  · simp only [segD1, segVertEdge, segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp (constDelta1 false 1) face1Map = face1Map := by
      apply simplexMap_ext; intro ⟨s, hs⟩; rfl
    rw [hf, hβ]
  · simp only [segD1, segVertEdge, segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp (constDelta1 true 1) face1Map = face0Map := by
      apply simplexMap_ext; intro ⟨s, hs⟩; rfl
    rw [hf, hβ]

private theorem segVertEdge_d0 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u u' : Fin (q + 1)) :
    segD0 X.toMultiSSet w i (segVertEdge hv t w p a ha u u') = segVert hv t w p a ha u' := by
  have hβ : (fun s : Fin 1 => if (face0Map.toFun s).val = 0 then u else u') = fun _ => u' := by
    funext s; simp only [face0Map, Nat.one_ne_zero, ↓reduceIte]
  by_cases hlt : a < v i
  · simp only [segD0, segVertEdge, segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp (constDelta1 false 1) face0Map = face1Map := by
      apply simplexMap_ext; intro ⟨s, hs⟩; rfl
    rw [hf, hβ]
  · simp only [segD0, segVertEdge, segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp (constDelta1 true 1) face0Map = face0Map := by
      apply simplexMap_ext; intro ⟨s, hs⟩; rfl
    rw [hf, hβ]

private theorem segStepEdge_d1 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    segD1 X.toMultiSSet w i (segStepEdge t w p k hk u u') = segVert hv t w p k (by omega) u := by
  simp only [segD1, segStepEdge, segVert, hk, ↓reduceDIte]
  rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
  have hβ : (fun s : Fin 1 => if (face1Map.toFun s).val = 0 then u else u') = fun _ => u := by
    funext s; simp only [face1Map, ↓reduceIte]
  rw [hβ]; rfl

private theorem segStepEdge_d0 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    segD0 X.toMultiSSet w i (segStepEdge t w p k hk u u') = segVert hv t w p (k + 1) (by omega) u' := by
  rw [← segVert_compat_pred hv t w p k hk u']
  simp only [segD0, segStepEdge]
  rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
  have hβ : (fun s : Fin 1 => if (face0Map.toFun s).val = 0 then u else u') = fun _ => u' := by
    funext s; simp only [face0Map, Nat.one_ne_zero, ↓reduceIte]
  rw [hβ]; rfl

private theorem segVertEdge_refl {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u : Fin (q + 1)) :
    segVertEdge hv t w p a ha u u = segS0 X.toMultiSSet w i (segVert hv t w p a ha u) := by
  have hβ : (fun s : Fin 2 => if s.val = 0 then u else u) = fun _ => u := by
    funext s; split <;> rfl
  by_cases hlt : a < v i
  · simp only [segVertEdge, segS0, segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp face1Map (degen0Map 1) = constDelta1 false 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; rfl
    rw [hf, hβ]
  · simp only [segVertEdge, segS0, segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp face0Map (degen0Map 1) = constDelta1 true 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; rfl
    rw [hf, hβ]

private theorem segVertEdge_comp {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u0 u1 u2 : Fin (q + 1)) :
    segComp X w i (segVertEdge hv t w p a ha u0 u1) (segVertEdge hv t w p a ha u1 u2)
      (by rw [segVertEdge_d0, segVertEdge_d1]) =
      segVertEdge hv t w p a ha u0 u2 := by
  let β2 : Fin 3 → Fin (q + 1) := fun s => if s.val = 0 then u0 else if s.val = 1 then u1 else u2
  have hβ01 : (fun s : Fin 2 => β2 (edge2Map2.toFun s)) = fun s => if s.val = 0 then u0 else u1 := by
    funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
  have hβ12 : (fun s : Fin 2 => β2 (edge2Map0.toFun s)) = fun s => if s.val = 0 then u1 else u2 := by
    funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
  have hβ02 : (fun s : Fin 2 => β2 (edge2Map1.toFun s)) = fun s => if s.val = 0 then u0 else u2 := by
    funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
  by_cases hlt : a < v i
  · let z := (t.edge ⟨a, hlt⟩).toFun (updateDim w i 2) (mkPrismSlice i 2 p (constDelta1 false 2) β2)
    have h := segComp_of_simplex2 X w i z
    have hf01 : SimplexMap.comp (constDelta1 false 2) edge2Map2 = constDelta1 false 1 :=
      simplexMap_ext (fun _ => rfl)
    have hf12 : SimplexMap.comp (constDelta1 false 2) edge2Map0 = constDelta1 false 1 :=
      simplexMap_ext (fun _ => rfl)
    have hf02 : SimplexMap.comp (constDelta1 false 2) edge2Map1 = constDelta1 false 1 :=
      simplexMap_ext (fun _ => rfl)
    have h01 : X.map (singleDirMapBetween w i edge2Map2) z = segVertEdge hv t w p a ha u0 u1 := by
      simp only [z, segVertEdge, hlt, ↓reduceDIte]
      rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_nat, hβ01, hf01]
    have h12 : X.map (singleDirMapBetween w i edge2Map0) z = segVertEdge hv t w p a ha u1 u2 := by
      simp only [z, segVertEdge, hlt, ↓reduceDIte]
      rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_nat, hβ12, hf12]
    have h02 : X.map (singleDirMapBetween w i edge2Map1) z = segVertEdge hv t w p a ha u0 u2 := by
      simp only [z, segVertEdge, hlt, ↓reduceDIte]
      rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_nat, hβ02, hf02]
    exact (segComp_congr X w i h01.symm h12.symm _ _).trans (h.symm.trans h02)
  · let z := (t.edge ⟨v i - 1, by omega⟩).toFun (updateDim w i 2) (mkPrismSlice i 2 p (constDelta1 true 2) β2)
    have h := segComp_of_simplex2 X w i z
    have hf01 : SimplexMap.comp (constDelta1 true 2) edge2Map2 = constDelta1 true 1 :=
      simplexMap_ext (fun _ => rfl)
    have hf12 : SimplexMap.comp (constDelta1 true 2) edge2Map0 = constDelta1 true 1 :=
      simplexMap_ext (fun _ => rfl)
    have hf02 : SimplexMap.comp (constDelta1 true 2) edge2Map1 = constDelta1 true 1 :=
      simplexMap_ext (fun _ => rfl)
    have h01 : X.map (singleDirMapBetween w i edge2Map2) z = segVertEdge hv t w p a ha u0 u1 := by
      simp only [z, segVertEdge, hlt, ↓reduceDIte]
      rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat, hβ01, hf01]
    have h12 : X.map (singleDirMapBetween w i edge2Map0) z = segVertEdge hv t w p a ha u1 u2 := by
      simp only [z, segVertEdge, hlt, ↓reduceDIte]
      rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat, hβ12, hf12]
    have h02 : X.map (singleDirMapBetween w i edge2Map1) z = segVertEdge hv t w p a ha u0 u2 := by
      simp only [z, segVertEdge, hlt, ↓reduceDIte]
      rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_nat, hβ02, hf02]
    exact (segComp_congr X w i h01.symm h12.symm _ _).trans (h.symm.trans h02)

private theorem segStep_slide_left {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    segComp X w i (segVertEdge hv t w p k (by omega) u u') (segStepEdge t w p k hk u' u')
      (by rw [segVertEdge_d0, segStepEdge_d1 hv]) =
      segStepEdge t w p k hk u u' := by
  let β2 : Fin 3 → Fin (q + 1) := fun s => if s.val = 0 then u else u'
  let z := (t.edge ⟨k, hk⟩).toFun (updateDim w i 2) (mkPrismSlice i 2 p s0Map1 β2)
  have h := segComp_of_simplex2 X w i z
  have h01 : X.map (singleDirMapBetween w i edge2Map2) z = segVertEdge hv t w p k (by omega) u u' := by
    simp only [z, segVertEdge, hk, ↓reduceDIte]
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp s0Map1 edge2Map2 = constDelta1 false 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    have hβ : (fun s : Fin 2 => β2 (edge2Map2.toFun s)) = fun s => if s.val = 0 then u else u' := by
      funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    rw [hf, hβ]
  have h12 : X.map (singleDirMapBetween w i edge2Map0) z = segStepEdge t w p k hk u' u' := by
    simp only [z, segStepEdge]
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp s0Map1 edge2Map0 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    have hβ : (fun s : Fin 2 => β2 (edge2Map0.toFun s)) = fun s => if s.val = 0 then u' else u' := by
      funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    rw [hf, hβ]
  have h02 : X.map (singleDirMapBetween w i edge2Map1) z = segStepEdge t w p k hk u u' := by
    simp only [z, segStepEdge]
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp s0Map1 edge2Map1 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    have hβ : (fun s : Fin 2 => β2 (edge2Map1.toFun s)) = fun s => if s.val = 0 then u else u' := by
      funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    rw [hf, hβ]
  exact (segComp_congr X w i h01.symm h12.symm _ _).trans (h.symm.trans h02)

private theorem segStep_slide_right {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    segComp X w i (segStepEdge t w p k hk u u) (segVertEdge hv t w p (k + 1) (by omega) u u')
      (by rw [segStepEdge_d0 hv, segVertEdge_d1]) =
      segStepEdge t w p k hk u u' := by
  let β2 : Fin 3 → Fin (q + 1) := fun s => if s.val = 2 then u' else u
  let z := (t.edge ⟨k, hk⟩).toFun (updateDim w i 2) (mkPrismSlice i 2 p s1Map1 β2)
  have h := segComp_of_simplex2 X w i z
  have h01 : X.map (singleDirMapBetween w i edge2Map2) z = segStepEdge t w p k hk u u := by
    simp only [z, segStepEdge]
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp s1Map1 edge2Map2 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    have hβ : (fun s : Fin 2 => β2 (edge2Map2.toFun s)) = fun s => if s.val = 0 then u else u := by
      funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    rw [hf, hβ]
  have h12 : X.map (singleDirMapBetween w i edge2Map0) z =
      segVertEdge hv t w p (k + 1) (by omega) u u' := by
    rw [← segVertEdge_compat_pred hv t w p k hk u u']
    simp only [z]
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp s1Map1 edge2Map0 = constDelta1 true 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    have hβ : (fun s : Fin 2 => β2 (edge2Map0.toFun s)) = fun s => if s.val = 0 then u else u' := by
      funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    rw [hf, hβ]
  have h02 : X.map (singleDirMapBetween w i edge2Map1) z = segStepEdge t w p k hk u u' := by
    simp only [z, segStepEdge]
    rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_nat]
    have hf : SimplexMap.comp s1Map1 edge2Map1 = SimplexMap.id 1 := by
      apply simplexMap_ext; intro ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    have hβ : (fun s : Fin 2 => β2 (edge2Map1.toFun s)) = fun s => if s.val = 0 then u else u' := by
      funext ⟨s, hs⟩; match s, hs with | 0, _ => rfl | 1, _ => rfl
    rw [hf, hβ]
  exact (segComp_congr X w i h01.symm h12.symm _ _).trans (h.symm.trans h02)

/-- Horizontal chain `C(a, a + d, u)` bundled with its `d0`-endpoint invariant. -/
private def segChainAux {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) :
    ∀ (d : Nat) (hd : a + d ≤ v i) (u : Fin (q + 1)),
      { e : X.obj (updateDim w i 1) // segD0 X.toMultiSSet w i e = segVert hv t w p (a + d) hd u }
  | 0, ha, u => ⟨segS0 X.toMultiSSet w i (segVert hv t w p a ha u), segD0_s0 _ _ _ _⟩
  | d + 1, hd, u =>
      let prev := segChainAux hv t w p a d (by omega) u
      ⟨segComp X w i prev.1 (segStepEdge t w p (a + d) (by omega) u u)
        (prev.2.trans (segStepEdge_d1 hv t w p (a + d) (by omega) u u).symm),
       (segComp_d0 _ _ _ _ _ _).trans (segStepEdge_d0 hv t w p (a + d) (by omega) u u)⟩

private def segChain {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a d : Nat) (hd : a + d ≤ v i) (u : Fin (q + 1)) : X.obj (updateDim w i 1) :=
  (segChainAux hv t w p a d hd u).1

private theorem segChain_d0 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a d : Nat) (hd : a + d ≤ v i) (u : Fin (q + 1)) :
    segD0 X.toMultiSSet w i (segChain hv t w p a d hd u) = segVert hv t w p (a + d) hd u :=
  (segChainAux hv t w p a d hd u).2

private theorem segChain_d1 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a d : Nat) (hd : a + d ≤ v i) (u : Fin (q + 1)) :
    segD1 X.toMultiSSet w i (segChain hv t w p a d hd u) = segVert hv t w p a (by omega) u := by
  induction d with
  | zero => exact segD1_s0 _ _ _ _
  | succ d ih =>
    exact (segComp_d1 _ _ _ _ _ _).trans (ih (by omega))

private theorem segChain_add {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a d1 d2 : Nat) (h : a + (d1 + d2) ≤ v i) (u : Fin (q + 1)) :
    segComp X w i (segChain hv t w p a d1 (by omega) u)
      (segChain hv t w p (a + d1) d2 (by omega) u)
      (by rw [segChain_d0, segChain_d1]) =
      segChain hv t w p a (d1 + d2) h u := by
  induction d2 with
  | zero =>
    have h1 := segComp_id_right X w i (segChain hv t w p a d1 (by omega) u)
    exact (segComp_congr X w i rfl (congrArg (segS0 X.toMultiSSet w i) (segChain_d0 hv t w p a d1 (by omega) u).symm) _ _).trans h1
  | succ d2 ih =>
    have hstep := ih (by omega)
    have hadd : a + d1 + d2 = a + (d1 + d2) := by omega
    have hstepeq : segStepEdge t w p (a + d1 + d2) (by omega) u u =
        segStepEdge t w p (a + (d1 + d2)) (by omega) u u := by
      simp only [segStepEdge, hadd]
    exact (segComp_assoc X w i _ _ _ _ _).symm.trans (segComp_congr X w i hstep hstepeq _ _)

private theorem segChain_slide {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a d : Nat) (hd : a + d ≤ v i) (u u' : Fin (q + 1)) :
    segComp X w i (segChain hv t w p a d hd u) (segVertEdge hv t w p (a + d) hd u u')
      (by rw [segChain_d0, segVertEdge_d1]) =
    segComp X w i (segVertEdge hv t w p a (by omega) u u') (segChain hv t w p a d hd u')
      (by rw [segVertEdge_d0, segChain_d1]) := by
  induction d with
  | zero =>
    have hL : segComp X w i (segChain hv t w p a 0 hd u) (segVertEdge hv t w p (a + 0) hd u u')
        (by rw [segChain_d0, segVertEdge_d1]) = segVertEdge hv t w p a hd u u' :=
      (segComp_congr X w i (congrArg (segS0 X.toMultiSSet w i) (segVertEdge_d1 hv t w p a hd u u').symm) rfl
        (by rw [segD0_s0, segVertEdge_d1]) (segD0_s0 _ _ _ _)).trans
        (segComp_id_left X w i (segVertEdge hv t w p a hd u u'))
    have hR : segComp X w i (segVertEdge hv t w p a hd u u') (segChain hv t w p a 0 hd u')
        (by rw [segVertEdge_d0, segChain_d1]) = segVertEdge hv t w p a hd u u' :=
      (segComp_congr X w i rfl (congrArg (segS0 X.toMultiSSet w i) (segVertEdge_d0 hv t w p a hd u u').symm)
        (by rw [segVertEdge_d0, segD1_s0]) (segD1_s0 _ _ _ _).symm).trans
        (segComp_id_right X w i (segVertEdge hv t w p a hd u u'))
    exact hL.trans hR.symm
  | succ d ih =>
    have hsl1 : segComp X w i (segStepEdge t w p (a + d) (by omega) u u)
        (segVertEdge hv t w p (a + d + 1) hd u u') (by rw [segStepEdge_d0 hv, segVertEdge_d1]) =
        segComp X w i (segVertEdge hv t w p (a + d) (by omega) u u')
          (segStepEdge t w p (a + d) (by omega) u' u') (by rw [segVertEdge_d0, segStepEdge_d1 hv]) :=
      (segStep_slide_right hv t w p (a + d) (by omega) u u').trans
        (segStep_slide_left hv t w p (a + d) (by omega) u u').symm
    have hih := ih (by omega)
    calc segComp X w i (segChain hv t w p a (d + 1) hd u) (segVertEdge hv t w p (a + (d + 1)) hd u u') _
        = segComp X w i (segChain hv t w p a d (by omega) u)
            (segComp X w i (segStepEdge t w p (a + d) (by omega) u u)
              (segVertEdge hv t w p (a + d + 1) hd u u') (by rw [segStepEdge_d0 hv, segVertEdge_d1])) _ :=
            segComp_assoc X w i _ _ _ _ _
      _ = segComp X w i (segChain hv t w p a d (by omega) u)
            (segComp X w i (segVertEdge hv t w p (a + d) (by omega) u u')
              (segStepEdge t w p (a + d) (by omega) u' u') (by rw [segVertEdge_d0, segStepEdge_d1 hv])) _ :=
            segComp_congr X w i rfl hsl1 _ _
      _ = segComp X w i
            (segComp X w i (segChain hv t w p a d (by omega) u)
              (segVertEdge hv t w p (a + d) (by omega) u u') (by rw [segChain_d0, segVertEdge_d1]))
            (segStepEdge t w p (a + d) (by omega) u' u') _ :=
            (segComp_assoc X w i _ _ _ _ _).symm
      _ = segComp X w i
            (segComp X w i (segVertEdge hv t w p a (by omega) u u')
              (segChain hv t w p a d (by omega) u') (by rw [segVertEdge_d0, segChain_d1]))
            (segStepEdge t w p (a + d) (by omega) u' u') _ :=
            segComp_congr X w i hih rfl _ _
      _ = segComp X w i (segVertEdge hv t w p a (by omega) u u') (segChain hv t w p a (d + 1) hd u') _ :=
            segComp_assoc X w i _ _ _ _ _

/-- Reconstructed 1-simplex in `X` for `(a ≤ b, u → u')`. -/
private def reconEdge {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (u u' : Fin (q + 1)) :
    X.obj (updateDim w i 1) :=
  segComp X w i (segVertEdge hv t w p a (by omega) u u')
    (segChain hv t w p a (b - a) (by omega) u')
    (by rw [segVertEdge_d0, segChain_d1])

private theorem reconEdge_d1 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (u u' : Fin (q + 1)) :
    segD1 X.toMultiSSet w i (reconEdge hv t w p a b hab hb u u') =
      segVert hv t w p a (by omega) u :=
  (segComp_d1 _ _ _ _ _ _).trans (segVertEdge_d1 hv _ _ _ _ _ _ _)

private theorem reconEdge_d0 {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (u u' : Fin (q + 1)) :
    segD0 X.toMultiSSet w i (reconEdge hv t w p a b hab hb u u') =
      segVert hv t w p b hb u' := by
  refine Eq.trans (segComp_d0 X w i _ _ _) ?_
  have h := segChain_d0 hv t w p a (b - a) (by omega) u'
  have hab' : a + (b - a) = b := by omega
  simpa only [hab'] using h

private theorem reconEdge_comp {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ v i)
    (u0 u1 u2 : Fin (q + 1)) :
    segComp X w i (reconEdge hv t w p a b hab (by omega) u0 u1)
      (reconEdge hv t w p b c hbc hc u1 u2)
      (by rw [reconEdge_d0, reconEdge_d1]) =
      reconEdge hv t w p a c (Nat.le_trans hab hbc) hc u0 u2 := by
  have hab' : a + (b - a) = b := by omega
  have hca' : (b - a) + (c - b) = c - a := by omega
  have hsl : segComp X w i (segChain hv t w p a (b - a) (by omega) u1)
      (segVertEdge hv t w p b (by omega) u1 u2)
      (by rw [segChain_d0, segVertEdge_d1]; simp only [hab']) =
      segComp X w i (segVertEdge hv t w p a (by omega) u1 u2)
        (segChain hv t w p a (b - a) (by omega) u2) (by rw [segVertEdge_d0, segChain_d1]) := by
    have h := segChain_slide hv t w p a (b - a) (by omega) u1 u2
    simpa only [hab'] using h
  have hV := segVertEdge_comp hv t w p a (by omega) u0 u1 u2
  have hC : segComp X w i (segChain hv t w p a (b - a) (by omega) u2)
      (segChain hv t w p b (c - b) (by omega) u2)
      (by rw [segChain_d0, segChain_d1]; simp only [hab']) =
      segChain hv t w p a (c - a) (by omega) u2 := by
    have h := segChain_add hv t w p a (b - a) (c - b) (by omega) u2
    simpa only [hab', hca'] using h
  calc segComp X w i (reconEdge hv t w p a b hab (by omega) u0 u1)
        (reconEdge hv t w p b c hbc hc u1 u2) (by rw [reconEdge_d0, reconEdge_d1])
      = segComp X w i (segVertEdge hv t w p a (by omega) u0 u1)
          (segComp X w i (segChain hv t w p a (b - a) (by omega) u1)
            (reconEdge hv t w p b c hbc hc u1 u2)
            (by rw [segChain_d0, reconEdge_d1]; simp only [hab']))
          (by rw [segVertEdge_d0, segComp_d1, segChain_d1]) :=
          segComp_assoc X w i _ _ _ _ _
    _ = segComp X w i (segVertEdge hv t w p a (by omega) u0 u1)
          (segComp X w i
            (segComp X w i (segChain hv t w p a (b - a) (by omega) u1)
              (segVertEdge hv t w p b (by omega) u1 u2)
              (by rw [segChain_d0, segVertEdge_d1]; simp only [hab']))
            (segChain hv t w p b (c - b) (by omega) u2)
            (by rw [segComp_d0, segVertEdge_d0, segChain_d1]))
          (by rw [segVertEdge_d0, segComp_d1, segComp_d1, segChain_d1]) :=
          segComp_congr X w i rfl (segComp_assoc X w i _ _ _ _ _).symm _ _
    _ = segComp X w i (segVertEdge hv t w p a (by omega) u0 u1)
          (segComp X w i
            (segComp X w i (segVertEdge hv t w p a (by omega) u1 u2)
              (segChain hv t w p a (b - a) (by omega) u2)
              (by rw [segVertEdge_d0, segChain_d1]))
            (segChain hv t w p b (c - b) (by omega) u2)
            (by rw [segComp_d0, segChain_d0, segChain_d1]; simp only [hab']))
          (by rw [segVertEdge_d0, segComp_d1, segComp_d1, segVertEdge_d1]) :=
          segComp_congr X w i rfl (segComp_congr X w i hsl rfl _ _) _ _
    _ = segComp X w i (segVertEdge hv t w p a (by omega) u0 u1)
          (segComp X w i (segVertEdge hv t w p a (by omega) u1 u2)
            (segComp X w i (segChain hv t w p a (b - a) (by omega) u2)
              (segChain hv t w p b (c - b) (by omega) u2)
              (by rw [segChain_d0, segChain_d1]; simp only [hab']))
            (by rw [segVertEdge_d0, segComp_d1, segChain_d1]))
          (by rw [segVertEdge_d0, segComp_d1, segVertEdge_d1]) :=
          segComp_congr X w i rfl (segComp_assoc X w i _ _ _ _ _) _ _
    _ = segComp X w i
          (segComp X w i (segVertEdge hv t w p a (by omega) u0 u1)
            (segVertEdge hv t w p a (by omega) u1 u2)
            (by rw [segVertEdge_d0, segVertEdge_d1]))
          (segComp X w i (segChain hv t w p a (b - a) (by omega) u2)
            (segChain hv t w p b (c - b) (by omega) u2)
            (by rw [segChain_d0, segChain_d1]; simp only [hab']))
          (by rw [segComp_d0, segVertEdge_d0, segComp_d1, segChain_d1]) :=
          (segComp_assoc X w i _ _ _ _ _).symm
    _ = reconEdge hv t w p a c (Nat.le_trans hab hbc) hc u0 u2 :=
          segComp_congr X w i hV hC _ _

private theorem reconEdge_step {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    reconEdge hv t w p k (k + 1) (by omega) (by omega) u u' =
      segStepEdge t w p k hk u u' := by
  have hksub : k + 1 - k = 1 := by omega
  have hC1 : segChain hv t w p k (k + 1 - k) (by omega) u' = segStepEdge t w p k hk u' u' := by
    have h1 : segChain hv t w p k 1 (by omega) u' = segStepEdge t w p k hk u' u' :=
      (segComp_congr X w i (congrArg (segS0 X.toMultiSSet w i) (segStepEdge_d1 hv t w p k hk u' u').symm) rfl _ _).trans
        (segComp_id_left X w i (segStepEdge t w p k hk u' u'))
    simpa only [hksub] using h1
  exact (segComp_congr X w i rfl hC1 _ _).trans (segStep_slide_left hv t w p k hk u u')

private theorem reconEdge_diag {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (a : Nat) (ha : a ≤ v i) (u u' : Fin (q + 1)) :
    reconEdge hv t w p a a (Nat.le_refl a) ha u u' =
      segVertEdge hv t w p a ha u u' := by
  have hasub : a - a = 0 := Nat.sub_self a
  have h0 : segChain hv t w p a (a - a) (by omega) u' =
      segS0 X.toMultiSSet w i (segD0 X.toMultiSSet w i (segVertEdge hv t w p a ha u u')) := by
    rw [segVertEdge_d0]
    have haux : ∀ (d : Nat) (hd : a + d ≤ v i), d = 0 →
        segChain hv t w p a d hd u' = segS0 X.toMultiSSet w i (segVert hv t w p a ha u') := by
      intro d hd hd0; subst hd0; rfl
    exact haux (a - a) (by omega) hasub
  exact (segComp_congr X w i rfl h0 _ _).trans (segComp_id_right X w i (segVertEdge hv t w p a ha u u'))

/-- Reconstructed simplex of `X` at arbitrary multi-index `w` from a `SpineTuple` in `RezkComp X`. -/
private def reconSimplex {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w) : X.obj w :=
  if hw0 : w i = 0 then
    (updateDim_same w i 0 hw0) ▸
      segVert hv t w p ((p i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).val
        (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).isLt)
        ((p i).2 ⟨0, Nat.zero_lt_succ _⟩)
  else if hw1 : w i = 1 then
    (updateDim_same w i 1 hw1) ▸
      reconEdge hv t w p
        ((p i).1.toFun ⟨0, by omega⟩).val
        ((p i).1.toFun ⟨1, by omega⟩).val
        ((p i).1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
        (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨1, by omega⟩).isLt)
        ((p i).2 ⟨0, by omega⟩)
        ((p i).2 ⟨1, by omega⟩)
  else
    X.segalInv w i (by omega)
      { edge := fun k =>
          reconEdge hv t w p
            ((p i).1.toFun ⟨k.val, by omega⟩).val
            ((p i).1.toFun ⟨k.val + 1, by omega⟩).val
            ((p i).1.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ _))
            (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨k.val + 1, by omega⟩).isLt)
            ((p i).2 ⟨k.val, by omega⟩)
            ((p i).2 ⟨k.val + 1, by omega⟩)
        compat := fun k hk => by
          change segD0 X.toMultiSSet w i _ = segD1 X.toMultiSSet w i _
          rw [reconEdge_d0, reconEdge_d1] }

private theorem mkPrismSlice_other_nat {n : Nat} {v w w' : Fin n → Nat} {q : Nat} (i : Fin n) (m : Nat)
    (g : ∀ j, SimplexMap (w' j) (w j)) (p : (rezkPrism v q).obj w)
    (σi : SimplexMap m 1) (βi : Fin (m + 1) → Fin (q + 1)) :
    (rezkPrism (updateDim v i 1) q).map (otherDirMap i m g) (mkPrismSlice i m p σi βi) =
      mkPrismSlice i m ((rezkPrism v q).map g p) σi βi := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [rezkPrism, mkPrismSlice, ↓reduceDIte]
    refine Prod.ext ?_ ?_
    · apply simplexMap_ext; intro s
      change ((_ : SimplexMap _ _).toFun ((otherDirMap j m g j).toFun s)).val = _
      rw [castSimplexMap_toFun (updateDim_self w j m) (updateDim_self v j 1),
          castSimplexMap_toFun (updateDim_self w' j m) (updateDim_self v j 1)]
      congr 1; congr 1
      exact Fin.ext (otherDirMap_self_val j m g s)
    · funext s
      exact congrArg βi (Fin.ext (otherDirMap_self_val j m g s))
  · simp only [rezkPrism, mkPrismSlice, hji, ↓reduceDIte]
    refine Prod.ext ?_ ?_
    · apply simplexMap_ext; intro s
      change ((_ : SimplexMap _ _).toFun ((otherDirMap i m g j).toFun s)).val = _
      rw [castSimplexMap_toFun (updateDim_ne w hji m) (updateDim_ne v hji 1),
          castSimplexMap_toFun (updateDim_ne w' hji m) (updateDim_ne v hji 1)]
      change ((p j).1.toFun _).val = ((p j).1.toFun ((g j).toFun _)).val
      congr 1; congr 1
      exact Fin.ext (otherDirMap_ne_val hji m g s)
    · funext s
      exact congrArg (p j).2 (Fin.ext (otherDirMap_ne_val hji m g s))

private theorem segVert_other_nat {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    {w w' : Fin n → Nat} (g : ∀ j, SimplexMap (w' j) (w j))
    (p : (rezkPrism v q).obj w) (a : Nat) (ha : a ≤ v i) (u : Fin (q + 1)) :
    X.map (otherDirMap i 0 g) (segVert hv t w p a ha u) =
      segVert hv t w' ((rezkPrism v q).map g p) a ha u := by
  by_cases hlt : a < v i
  · simp only [segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_other_nat]
  · simp only [segVert, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_other_nat]

private theorem segVertEdge_other_nat {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    {w w' : Fin n → Nat} (g : ∀ j, SimplexMap (w' j) (w j))
    (p : (rezkPrism v q).obj w) (a : Nat) (ha : a ≤ v i) (u u' : Fin (q + 1)) :
    X.map (otherDirMap i 1 g) (segVertEdge hv t w p a ha u u') =
      segVertEdge hv t w' ((rezkPrism v q).map g p) a ha u u' := by
  by_cases hlt : a < v i
  · simp only [segVertEdge, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨a, hlt⟩).nat, mkPrismSlice_other_nat]
  · simp only [segVertEdge, hlt, ↓reduceDIte]
    rw [← (t.edge ⟨v i - 1, by omega⟩).nat, mkPrismSlice_other_nat]

private theorem segStepEdge_other_nat {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    {w w' : Fin n → Nat} (g : ∀ j, SimplexMap (w' j) (w j))
    (p : (rezkPrism v q).obj w) (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)) :
    X.map (otherDirMap i 1 g) (segStepEdge t w p k hk u u') =
      segStepEdge t w' ((rezkPrism v q).map g p) k hk u u' := by
  simp only [segStepEdge]
  rw [← (t.edge ⟨k, hk⟩).nat, mkPrismSlice_other_nat]

private theorem segChain_other_nat {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    {w w' : Fin n → Nat} (g : ∀ j, SimplexMap (w' j) (w j))
    (p : (rezkPrism v q).obj w) (a d : Nat) (hd : a + d ≤ v i) (u : Fin (q + 1)) :
    X.map (otherDirMap i 1 g) (segChain hv t w p a d hd u) =
      segChain hv t w' ((rezkPrism v q).map g p) a d hd u := by
  induction d with
  | zero =>
    change X.map (otherDirMap i 1 g) (segS0 X.toMultiSSet w i (segVert hv t w p a hd u)) =
      segS0 X.toMultiSSet w' i (segVert hv t w' ((rezkPrism v q).map g p) a hd u)
    simp only [segS0]
    rw [← X.map_comp, ← otherDirMap_comm_between, X.map_comp, segVert_other_nat]
  | succ d ih =>
    change X.map (otherDirMap i 1 g) (segComp X w i _ _ _) = segComp X w' i _ _ _
    rw [segComp_nat_other]
    exact segComp_congr X w' i (ih (by omega)) (segStepEdge_other_nat t g p (a + d) (by omega) u u) _ _

private theorem reconEdge_other_nat {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    {w w' : Fin n → Nat} (g : ∀ j, SimplexMap (w' j) (w j))
    (p : (rezkPrism v q).obj w)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (u u' : Fin (q + 1)) :
    X.map (otherDirMap i 1 g) (reconEdge hv t w p a b hab hb u u') =
      reconEdge hv t w' ((rezkPrism v q).map g p) a b hab hb u u' := by
  simp only [reconEdge]
  rw [segComp_nat_other]
  exact segComp_congr X w' i
    (segVertEdge_other_nat hv t g p a (by omega) u u')
    (segChain_other_nat hv t g p a (b - a) (by omega) u') _ _

private theorem reconSimplex_edge_eval {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (r s : Nat) (hrs : r ≤ s) (hs : s ≤ w i) :
    X.map (singleDirMapFrom w i (edgeMap1 (w i) r s hrs hs)) (reconSimplex hv t w p) =
      reconEdge hv t w p
        ((p i).1.toFun ⟨r, by omega⟩).val
        ((p i).1.toFun ⟨s, by omega⟩).val
        ((p i).1.mono ⟨r, by omega⟩ ⟨s, by omega⟩ hrs)
        (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨s, by omega⟩).isLt)
        ((p i).2 ⟨r, by omega⟩)
        ((p i).2 ⟨s, by omega⟩) := by
  by_cases hw0 : w i = 0
  · have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hr0; subst hs0
    simp only [reconSimplex, hw0, ↓reduceDIte]
    have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (x : X.obj u)
        (M : ∀ j, SimplexMap (updateDim w i 1 j) (u j)),
        (∀ j s', ((singleDirMapFrom w i (edgeMap1 (w i) 0 0 hrs hs) j).toFun s').val = ((M j).toFun s').val) →
        X.map (singleDirMapFrom w i (edgeMap1 (w i) 0 0 hrs hs)) (hu ▸ x) = X.map M x := by
      intro u hu x M hM; subst hu; congr 1; funext j; exact simplexMap_ext (hM j)
    rw [hcast _ (updateDim_same w i 0 hw0) _ (singleDirMapBetween w i (degen0Map 1))]
    · rw [reconEdge_diag, segVertEdge_refl]; rfl
    · intro j s'
      by_cases hji : j = i
      · subst hji
        rw [singleDirMapFrom_self_val, singleDirMapBetween_self_val]
        simp only [edgeMap1, degen0Map]; split <;> rfl
      · rw [singleDirMapFrom_ne_val _ hji, singleDirMapBetween_ne_val _ hji]
  · by_cases hw1 : w i = 1
    · rw [reconSimplex, dif_neg hw0, dif_pos hw1]
      have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (x : X.obj u)
          (M : ∀ j, SimplexMap (updateDim w i 1 j) (u j)),
          (∀ j s', ((singleDirMapFrom w i (edgeMap1 (w i) r s hrs hs) j).toFun s').val = ((M j).toFun s').val) →
          X.map (singleDirMapFrom w i (edgeMap1 (w i) r s hrs hs)) (hu ▸ x) = X.map M x := by
        intro u hu x M hM; subst hu; congr 1; funext j; exact simplexMap_ext (hM j)
      have hcases : (r = 0 ∧ s = 0) ∨ (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcast _ (updateDim_same w i 1 hw1) _ (singleDirMapBetween w i (SimplexMap.comp face1Map (degen0Map 1)))]
        · rw [← singleDirMapBetween_comp, X.map_comp]
          change segS0 X.toMultiSSet w i (segD1 X.toMultiSSet w i (reconEdge hv t w p _ _ _ _ _ _)) = _
          rw [reconEdge_d1, reconEdge_diag, segVertEdge_refl]
        · intro j s'
          by_cases hji : j = i
          · subst hji
            rw [singleDirMapFrom_self_val, singleDirMapBetween_self_val]
            simp only [edgeMap1, SimplexMap.comp, face1Map, degen0Map]; split <;> rfl
          · rw [singleDirMapFrom_ne_val _ hji, singleDirMapBetween_ne_val _ hji]
      · rw [hcast _ (updateDim_same w i 1 hw1) _ (singleDirMapBetween w i (SimplexMap.id 1))]
        · rw [singleDirMapBetween_id, X.map_id]
        · intro j s'
          by_cases hji : j = i
          · subst hji
            rw [singleDirMapFrom_self_val, singleDirMapBetween_self_val]
            have hs' : s'.val = 0 ∨ s'.val = 1 := by have := Nat.lt_of_lt_of_eq s'.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hs' with h0 | h1
            · simp only [edgeMap1, SimplexMap.id, h0, ↓reduceIte]
            · simp only [edgeMap1, SimplexMap.id, h1, Nat.one_ne_zero, ↓reduceIte]
          · rw [singleDirMapFrom_ne_val _ hji, singleDirMapBetween_ne_val _ hji]
      · rw [hcast _ (updateDim_same w i 1 hw1) _ (singleDirMapBetween w i (SimplexMap.comp face0Map (degen0Map 1)))]
        · rw [← singleDirMapBetween_comp, X.map_comp]
          change segS0 X.toMultiSSet w i (segD0 X.toMultiSSet w i (reconEdge hv t w p _ _ _ _ _ _)) = _
          rw [reconEdge_d0, reconEdge_diag, segVertEdge_refl]
        · intro j s'
          by_cases hji : j = i
          · subst hji
            rw [singleDirMapFrom_self_val, singleDirMapBetween_self_val]
            simp only [edgeMap1, SimplexMap.comp, face0Map, degen0Map]; split <;> rfl
          · rw [singleDirMapFrom_ne_val _ hji, singleDirMapBetween_ne_val _ hji]
    · have hge2 : 2 ≤ w i := by omega
      rw [reconSimplex, dif_neg hw0, dif_neg hw1]
      let tup : SpineTuple (constSpace X.toMultiSSet) w i 0 :=
        { edge := fun k =>
            reconEdge hv t w p
              ((p i).1.toFun ⟨k.val, by omega⟩).val
              ((p i).1.toFun ⟨k.val + 1, by omega⟩).val
              ((p i).1.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ _))
              (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨k.val + 1, by omega⟩).isLt)
              ((p i).2 ⟨k.val, by omega⟩)
              ((p i).2 ⟨k.val + 1, by omega⟩)
          compat := fun k hk => by
            change segD0 X.toMultiSSet w i _ = segD1 X.toMultiSSet w i _
            rw [reconEdge_d0, reconEdge_d1] }
      let z := X.segalInv w i hge2 tup
      change X.map (singleDirMapFrom w i (edgeMap1 (w i) r s hrs hs)) z = _
      have hspine : ∀ (k : Nat) (hk : k < w i),
          X.map (singleDirMapFrom w i (spineMap (w i) ⟨k, hk⟩)) z =
            reconEdge hv t w p
              ((p i).1.toFun ⟨k, by omega⟩).val
              ((p i).1.toFun ⟨k + 1, by omega⟩).val
              ((p i).1.mono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Nat.le_succ _))
              (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨k + 1, by omega⟩).isLt)
              ((p i).2 ⟨k, by omega⟩)
              ((p i).2 ⟨k + 1, by omega⟩) := fun k hk =>
        congrArg (fun tup' => tup'.edge ⟨k, hk⟩) (X.segal_right_inv w i hge2 tup)
      suffices hind : ∀ (d : Nat) (hd : r + d ≤ w i),
          X.map (singleDirMapFrom w i (edgeMap1 (w i) r (r + d) (by omega) hd)) z =
            reconEdge hv t w p
              ((p i).1.toFun ⟨r, by omega⟩).val
              ((p i).1.toFun ⟨r + d, by omega⟩).val
              ((p i).1.mono ⟨r, by omega⟩ ⟨r + d, by omega⟩ (Nat.le_add_right r d))
              (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨r + d, by omega⟩).isLt)
              ((p i).2 ⟨r, by omega⟩)
              ((p i).2 ⟨r + d, by omega⟩) by
        have hsr : r + (s - r) = s := by omega
        simpa only [hsr] using hind (s - r) (by omega)
      intro d
      induction d with
      | zero =>
        intro hd
        by_cases hrlt : r < w i
        · have hf : edgeMap1 (w i) r (r + 0) (by omega) hd =
              SimplexMap.comp (spineMap (w i) ⟨r, hrlt⟩) (SimplexMap.comp face1Map (degen0Map 1)) := by
            apply simplexMap_ext; intro ⟨t', ht'⟩; match t', ht' with | 0, _ => rfl | 1, _ => rfl
          rw [hf, ← singleDirMapFrom_comp_between, X.map_comp, hspine r hrlt,
              ← singleDirMapBetween_comp, X.map_comp]
          change segS0 X.toMultiSSet w i (segD1 X.toMultiSSet w i _) = _
          simp only [Nat.add_zero]
          rw [reconEdge_d1, reconEdge_diag, segVertEdge_refl]
        · have hreq : r = w i := by omega
          have hf : edgeMap1 (w i) r (r + 0) (by omega) hd =
              SimplexMap.comp (spineMap (w i) ⟨w i - 1, by omega⟩) (SimplexMap.comp face0Map (degen0Map 1)) := by
            apply simplexMap_ext; intro ⟨t', ht'⟩
            match t', ht' with
            | 0, _ => simp only [edgeMap1, SimplexMap.comp, spineMap, face0Map, degen0Map, Nat.one_ne_zero, ↓reduceIte]; omega
            | 1, _ => simp only [edgeMap1, SimplexMap.comp, spineMap, face0Map, degen0Map, Nat.one_ne_zero, ↓reduceIte]; omega
          rw [hf, ← singleDirMapFrom_comp_between, X.map_comp, hspine (w i - 1) (by omega),
              ← singleDirMapBetween_comp, X.map_comp]
          change segS0 X.toMultiSSet w i (segD0 X.toMultiSSet w i _) = _
          simp only [Nat.add_zero]
          rw [reconEdge_d0, reconEdge_diag, segVertEdge_refl]
          have h1 : w i - 1 + 1 = r := by omega
          simp only [h1]
      | succ d ih =>
        intro hd
        let tri := triMap2 (w i) r (r + d) (r + d + 1) (by omega) (by omega) hd
        let z2 := X.map (singleDirMapFrom w i tri) z
        have h2 := segComp_of_simplex2 X w i z2
        have h02 : X.map (singleDirMapBetween w i edge2Map1) z2 =
            X.map (singleDirMapFrom w i (edgeMap1 (w i) r (r + d + 1) (by omega) hd)) z := by
          simp only [z2, ← X.map_comp, singleDirMapFrom_comp_between]
          congr 2; apply simplexMap_ext; intro ⟨t', ht'⟩; match t', ht' with | 0, _ => rfl | 1, _ => rfl
        have h01 : X.map (singleDirMapBetween w i edge2Map2) z2 =
            X.map (singleDirMapFrom w i (edgeMap1 (w i) r (r + d) (by omega) (by omega))) z := by
          simp only [z2, ← X.map_comp, singleDirMapFrom_comp_between]
          congr 2; apply simplexMap_ext; intro ⟨t', ht'⟩; match t', ht' with | 0, _ => rfl | 1, _ => rfl
        have h12 : X.map (singleDirMapBetween w i edge2Map0) z2 =
            X.map (singleDirMapFrom w i (spineMap (w i) ⟨r + d, by omega⟩)) z := by
          simp only [z2, ← X.map_comp, singleDirMapFrom_comp_between]
          congr 2; apply simplexMap_ext; intro ⟨t', ht'⟩; match t', ht' with | 0, _ => rfl | 1, _ => rfl
        change X.map (singleDirMapFrom w i (edgeMap1 (w i) r (r + d + 1) (by omega) hd)) z = _; rw [← h02, h2]
        exact (segComp_congr X w i (h01.trans (ih (by omega))) (h12.trans (hspine (r + d) (by omega))) _ _).trans
          (reconEdge_comp hv t w p _ _ _ _ _ _ _ _ _)

private theorem reconSimplex_vert_eval {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (r : Nat) (hr : r ≤ w i) :
    X.map (singleDirMapFrom w i (constSimplexMap 0 (w i) ⟨r, by omega⟩)) (reconSimplex hv t w p) =
      segVert hv t w p
        ((p i).1.toFun ⟨r, by omega⟩).val
        (Nat.lt_succ_iff.mp ((p i).1.toFun ⟨r, by omega⟩).isLt)
        ((p i).2 ⟨r, by omega⟩) := by
  have hm : constSimplexMap 0 (w i) ⟨r, by omega⟩ =
      SimplexMap.comp (edgeMap1 (w i) r r (Nat.le_refl r) hr) face1Map := by
    apply simplexMap_ext; intro ⟨t', ht'⟩; rfl
  rw [hm, ← singleDirMapFrom_comp_between, X.map_comp, reconSimplex_edge_eval]
  exact reconEdge_d1 hv t w p _ _ _ _ _ _

private theorem reconSimplex_nat {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q)
    {w w' : Fin n → Nat} (g : ∀ j, SimplexMap (w' j) (w j))
    (p : (rezkPrism v q).obj w) :
    X.map g (reconSimplex hv t w p) = reconSimplex hv t w' ((rezkPrism v q).map g p) := by
  by_cases hw0 : w' i = 0
  · have hR : reconSimplex hv t w' ((rezkPrism v q).map g p) =
        (updateDim_same w' i 0 hw0) ▸
          segVert hv t w' ((rezkPrism v q).map g p)
            ((((rezkPrism v q).map g p) i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).val
            (Nat.lt_succ_iff.mp ((((rezkPrism v q).map g p) i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).isLt)
            ((((rezkPrism v q).map g p) i).2 ⟨0, Nat.zero_lt_succ _⟩) := by
      rw [reconSimplex, dif_pos hw0]
    rw [hR]
    have hmap : X.map g (reconSimplex hv t w p) =
        (updateDim_same w' i 0 hw0) ▸
          X.map (otherDirMap i 0 g)
            (X.map (singleDirMapFrom w i (constSimplexMap 0 (w i) ((g i).toFun ⟨0, Nat.zero_lt_succ _⟩)))
              (reconSimplex hv t w p)) := by
      rw [← X.map_comp]
      have hcast : ∀ (u : Fin n → Nat) (hu : u = w') (M : ∀ j, SimplexMap (u j) (w j)),
          (∀ j s, ((g j).toFun s).val = ((M j).toFun ⟨s.val, by rw [hu]; exact s.isLt⟩).val) →
          X.map g (reconSimplex hv t w p) = hu ▸ X.map M (reconSimplex hv t w p) := by
        intro u hu M hM; subst hu; congr 1; funext j; exact simplexMap_ext (hM j)
      apply hcast _ (updateDim_same w' i 0 hw0)
      intro j s
      by_cases hji : j = i
      · subst hji
        change ((g j).toFun s).val = ((singleDirMapFrom w j _ j).toFun ((otherDirMap j 0 g j).toFun _)).val
        rw [singleDirMapFrom_self_val]
        have hs0 : s.val = 0 := by omega
        congr 2; exact Fin.ext hs0
      · change ((g j).toFun s).val = ((singleDirMapFrom w i _ j).toFun ((otherDirMap i 0 g j).toFun _)).val
        rw [singleDirMapFrom_ne_val _ hji, otherDirMap_ne_val hji]
    rw [hmap, reconSimplex_vert_eval hv t w p _ (Nat.lt_succ_iff.mp ((g i).toFun ⟨0, by omega⟩).isLt), segVert_other_nat]; rfl
  · by_cases hw1 : w' i = 1
    · have hR : reconSimplex hv t w' ((rezkPrism v q).map g p) =
          (updateDim_same w' i 1 hw1) ▸
            reconEdge hv t w' ((rezkPrism v q).map g p)
              ((((rezkPrism v q).map g p) i).1.toFun ⟨0, by omega⟩).val
              ((((rezkPrism v q).map g p) i).1.toFun ⟨1, by omega⟩).val
              ((((rezkPrism v q).map g p) i).1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
              (Nat.lt_succ_iff.mp ((((rezkPrism v q).map g p) i).1.toFun ⟨1, by omega⟩).isLt)
              ((((rezkPrism v q).map g p) i).2 ⟨0, by omega⟩)
              ((((rezkPrism v q).map g p) i).2 ⟨1, by omega⟩) := by
        rw [reconSimplex, dif_neg hw0, dif_pos hw1]
      rw [hR]
      let r0 := ((g i).toFun ⟨0, by omega⟩).val
      let s0 := ((g i).toFun ⟨1, by omega⟩).val
      have hrs : r0 ≤ s0 := (g i).mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      have hs0 : s0 ≤ w i := Nat.lt_succ_iff.mp ((g i).toFun ⟨1, by omega⟩).isLt
      have hmap : X.map g (reconSimplex hv t w p) =
          (updateDim_same w' i 1 hw1) ▸
            X.map (otherDirMap i 1 g)
              (X.map (singleDirMapFrom w i (edgeMap1 (w i) r0 s0 hrs hs0))
                (reconSimplex hv t w p)) := by
        rw [← X.map_comp]
        have hcast : ∀ (u : Fin n → Nat) (hu : u = w') (M : ∀ j, SimplexMap (u j) (w j)),
            (∀ j s, ((g j).toFun s).val = ((M j).toFun ⟨s.val, by rw [hu]; exact s.isLt⟩).val) →
            X.map g (reconSimplex hv t w p) = hu ▸ X.map M (reconSimplex hv t w p) := by
          intro u hu M hM; subst hu; congr 1; funext j; exact simplexMap_ext (hM j)
        apply hcast _ (updateDim_same w' i 1 hw1)
        intro j s
        by_cases hji : j = i
        · subst hji
          change ((g j).toFun s).val = ((singleDirMapFrom w j _ j).toFun ((otherDirMap j 1 g j).toFun _)).val
          rw [singleDirMapFrom_self_val]
          have hval : ((otherDirMap j 1 g j).toFun ⟨s.val, by rw [updateDim_same w' j 1 hw1]; exact s.isLt⟩).val = s.val :=
            otherDirMap_self_val j 1 g _
          have hs_cases : s.val = 0 ∨ s.val = 1 := by omega
          rcases hs_cases with hs0' | hs1'
          · simp only [edgeMap1]; rw [hval]; simp only [hs0', ↓reduceIte]; exact congrArg (fun x => ((g j).toFun x).val) (Fin.ext hs0')
          · simp only [edgeMap1]; rw [hval]; simp only [hs1', Nat.one_ne_zero, ↓reduceIte]; exact congrArg (fun x => ((g j).toFun x).val) (Fin.ext hs1')
        · change ((g j).toFun s).val = ((singleDirMapFrom w i _ j).toFun ((otherDirMap i 1 g j).toFun _)).val
          rw [singleDirMapFrom_ne_val _ hji, otherDirMap_ne_val hji]
      rw [hmap, reconSimplex_edge_eval, reconEdge_other_nat]
      rfl
    · have hge2 : 2 ≤ w' i := by omega
      have hR : reconSimplex hv t w' ((rezkPrism v q).map g p) =
          X.segalInv w' i hge2
            { edge := fun k =>
                reconEdge hv t w' ((rezkPrism v q).map g p)
                  ((((rezkPrism v q).map g p) i).1.toFun ⟨k.val, by omega⟩).val
                  ((((rezkPrism v q).map g p) i).1.toFun ⟨k.val + 1, by omega⟩).val
                  ((((rezkPrism v q).map g p) i).1.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ _))
                  (Nat.lt_succ_iff.mp ((((rezkPrism v q).map g p) i).1.toFun ⟨k.val + 1, by omega⟩).isLt)
                  ((((rezkPrism v q).map g p) i).2 ⟨k.val, by omega⟩)
                  ((((rezkPrism v q).map g p) i).2 ⟨k.val + 1, by omega⟩)
              compat := fun k hk => by
                change segD0 X.toMultiSSet w' i _ = segD1 X.toMultiSSet w' i _
                rw [reconEdge_d0, reconEdge_d1] } := by
        rw [reconSimplex, dif_neg hw0, dif_neg hw1]
      rw [hR, ← X.segal_left_inv w' i hge2 (X.map g (reconSimplex hv t w p))]
      congr 1
      apply spineTuple_ext; intro ⟨k, hk⟩
      change X.map (singleDirMapFrom w' i (spineMap (w' i) ⟨k, hk⟩)) (X.map g (reconSimplex hv t w p)) = _
      rw [← X.map_comp]
      let r0 := ((g i).toFun ⟨k, by omega⟩).val
      let s0 := ((g i).toFun ⟨k + 1, by omega⟩).val
      have hrs : r0 ≤ s0 := (g i).mono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Nat.le_succ _)
      have hs0 : s0 ≤ w i := Nat.lt_succ_iff.mp ((g i).toFun ⟨k + 1, by omega⟩).isLt
      have hmap : (fun j => SimplexMap.comp (g j) (singleDirMapFrom w' i (spineMap (w' i) ⟨k, hk⟩) j)) =
          (fun j => SimplexMap.comp (singleDirMapFrom w i (edgeMap1 (w i) r0 s0 hrs hs0) j) (otherDirMap i 1 g j)) := by
        funext j
        by_cases hji : j = i
        · subst hji
          apply simplexMap_ext; intro s
          change ((g j).toFun ((singleDirMapFrom w' j (spineMap (w' j) ⟨k, hk⟩) j).toFun s)).val =
            ((singleDirMapFrom w j (edgeMap1 (w j) r0 s0 hrs hs0) j).toFun ((otherDirMap j 1 g j).toFun s)).val
          rw [singleDirMapFrom_self_val]
          have hs_cases : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          have hL := singleDirMapFrom_self_val w' j (spineMap (w' j) ⟨k, hk⟩) s
          have hR := otherDirMap_self_val j 1 g s
          rcases hs_cases with h0 | h1
          · simp only [spineMap, h0, ↓reduceIte] at hL
            simp only [edgeMap1, hR, h0, ↓reduceIte]
            congr 1; congr 1; exact Fin.ext hL
          · simp only [spineMap, h1, Nat.one_ne_zero, ↓reduceIte] at hL
            simp only [edgeMap1, hR, h1, Nat.one_ne_zero, ↓reduceIte]
            congr 1; congr 1; exact Fin.ext hL
        · apply simplexMap_ext; intro s
          change ((g j).toFun ((singleDirMapFrom w' i _ j).toFun s)).val =
            ((singleDirMapFrom w i _ j).toFun ((otherDirMap i 1 g j).toFun s)).val
          rw [singleDirMapFrom_ne_val _ hji, otherDirMap_ne_val hji]
          congr 1; congr 1; exact Fin.ext (singleDirMapFrom_ne_val w' hji _ s)
      rw [hmap, X.map_comp, reconSimplex_edge_eval, reconEdge_other_nat]
      rfl

private def reconHom {n : Nat} {X : StrictNFoldSegalSet n}
    {v : Fin n → Nat} {i : Fin n} {q : Nat} (hv : 2 ≤ v i)
    (t : SpineTuple (RezkComp X.toMultiSSet) v i q) :
    (RezkComp X.toMultiSSet).obj v q where
  toFun := fun w p => reconSimplex hv t w p
  nat := fun g p => (reconSimplex_nat hv t g p).symm

private theorem rezkComp_isStrictNFoldSegalSpace {n : Nat} (X : StrictNFoldSegalSet n) :
    IsStrictNFoldSegalSpace (RezkComp X.toMultiSSet) := by
  intro v i q hv
  refine ⟨reconHom hv, ?_, ?_⟩
  · -- Left inverse: `reconHom hv (segalSpineMap ... φ) = φ`
    intro φ
    apply multiSSetHom_ext; intro w p
    let t := segalSpineMap (RezkComp X.toMultiSSet) v i q φ
    have hvert : ∀ (a : Nat) (ha : a ≤ v i) (u : Fin (q + 1)),
        segVert hv t w p a ha u =
          φ.toFun (updateDim w i 0) (fun j =>
            if hji : j = i then
              ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 0 j = 0).symm ▸
                (hji ▸ constSimplexMap 0 (v i) ⟨a, by omega⟩),
               fun _ => u)
            else
              ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 0 j = w j).symm ▸ (p j).1,
               fun s => (p j).2 ⟨s.val, by have := s.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)) := by
      intro a ha u
      by_cases hlt : a < v i
      · simp only [segVert, t, segalSpineMap, RezkComp, hlt, ↓reduceDIte]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [mkPrismSlice, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v j (spineMap (v j) ⟨a, hlt⟩) j).toFun _).val = _
          rw [singleDirMapFrom_self_val]
          simp only [spineMap]
          rw [castSimplexMap_toFun (updateDim_self w j 0) (updateDim_self v j 1),
              castSimplexMap_left (updateDim_self w j 0)]
          simp only [face1Map, constSimplexMap, ↓reduceIte]
        · simp only [mkPrismSlice, hji, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v i _ j).toFun _).val = _
          rw [singleDirMapFrom_ne_val _ hji,
              castSimplexMap_toFun (updateDim_ne w hji 0) (updateDim_ne v hji 1),
              castSimplexMap_left (updateDim_ne w hji 0)]
      · simp only [segVert, t, segalSpineMap, RezkComp, hlt, ↓reduceDIte]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [mkPrismSlice, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v j (spineMap (v j) ⟨v j - 1, by omega⟩) j).toFun _).val = _
          rw [singleDirMapFrom_self_val]
          simp only [spineMap]
          rw [castSimplexMap_toFun (updateDim_self w j 0) (updateDim_self v j 1),
              castSimplexMap_left (updateDim_self w j 0)]
          simp only [face0Map, constSimplexMap, Nat.one_ne_zero, ↓reduceIte]
          omega
        · simp only [mkPrismSlice, hji, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v i _ j).toFun _).val = _
          rw [singleDirMapFrom_ne_val _ hji,
              castSimplexMap_toFun (updateDim_ne w hji 0) (updateDim_ne v hji 1),
              castSimplexMap_left (updateDim_ne w hji 0)]
    let mk1 := fun (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (u u' : Fin (q + 1)) =>
      (fun j =>
        if hji : j = i then
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 1 j = 1).symm ▸
            (hji ▸ edgeMap1 (v i) a b hab hb),
           fun s => if s.val = 0 then u else u')
        else
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 1 j = w j).symm ▸ (p j).1,
           fun s => (p j).2 ⟨s.val, by have := s.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
      : (rezkPrism v q).obj (updateDim w i 1))
    have hvedge : ∀ (a : Nat) (ha : a ≤ v i) (u u' : Fin (q + 1)),
        segVertEdge hv t w p a ha u u' = φ.toFun (updateDim w i 1) (mk1 a a (Nat.le_refl a) ha u u') := by
      intro a ha u u'
      by_cases hlt : a < v i
      · simp only [segVertEdge, t, segalSpineMap, RezkComp, hlt, ↓reduceDIte]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [mkPrismSlice, mk1, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v j (spineMap (v j) ⟨a, hlt⟩) j).toFun _).val = _
          rw [singleDirMapFrom_self_val]
          simp only [spineMap]
          rw [castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1),
              castSimplexMap_left (updateDim_self w j 1)]
          simp only [constDelta1, edgeMap1, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        · simp only [mkPrismSlice, mk1, hji, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v i _ j).toFun _).val = _
          rw [singleDirMapFrom_ne_val _ hji,
              castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 1),
              castSimplexMap_left (updateDim_ne w hji 1)]
      · simp only [segVertEdge, t, segalSpineMap, RezkComp, hlt, ↓reduceDIte]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [mkPrismSlice, mk1, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v j (spineMap (v j) ⟨v j - 1, by omega⟩) j).toFun _).val = _
          rw [singleDirMapFrom_self_val]
          simp only [spineMap]
          rw [castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1),
              castSimplexMap_left (updateDim_self w j 1)]
          simp only [constDelta1, edgeMap1, Nat.one_ne_zero, ↓reduceIte]
          split <;> (dsimp only; omega)
        · simp only [mkPrismSlice, mk1, hji, ↓reduceDIte]
          refine Prod.ext ?_ rfl
          apply simplexMap_ext; intro s
          change ((singleDirMapFrom v i _ j).toFun _).val = _
          rw [singleDirMapFrom_ne_val _ hji,
              castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 1),
              castSimplexMap_left (updateDim_ne w hji 1)]
    have hstep : ∀ (k : Nat) (hk : k < v i) (u u' : Fin (q + 1)),
        segStepEdge t w p k hk u u' = φ.toFun (updateDim w i 1) (mk1 k (k + 1) (by omega) (by omega) u u') := by
      intro k hk u u'
      simp only [segStepEdge, t, segalSpineMap, RezkComp]
      congr 1; funext j
      by_cases hji : j = i
      · subst hji
        simp only [mkPrismSlice, mk1, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        change ((singleDirMapFrom v j (spineMap (v j) ⟨k, hk⟩) j).toFun _).val = _
        rw [singleDirMapFrom_self_val]
        simp only [spineMap]
        rw [castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1),
            castSimplexMap_left (updateDim_self w j 1)]
        simp only [SimplexMap.id, edgeMap1]
        by_cases hs0 : s.val = 0 <;> simp only [hs0, ↓reduceIte]
      · simp only [mkPrismSlice, mk1, hji, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        change ((singleDirMapFrom v i _ j).toFun _).val = _
        rw [singleDirMapFrom_ne_val _ hji,
            castSimplexMap_toFun (updateDim_ne w hji 1) (updateDim_ne v hji 1),
            castSimplexMap_left (updateDim_ne w hji 1)]
    have hphi_comp : ∀ (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ v i) (u0 u1 u2 : Fin (q + 1)),
        segComp X w i (φ.toFun (updateDim w i 1) (mk1 a b hab (by omega) u0 u1))
          (φ.toFun (updateDim w i 1) (mk1 b c hbc hc u1 u2))
          (by
            refine (φ.nat (singleDirMapBetween w i face0Map) (mk1 a b hab (by omega) u0 u1)).symm.trans
              ((congrArg (φ.toFun (updateDim w i 0)) ?_).trans
                (φ.nat (singleDirMapBetween w i face1Map) (mk1 b c hbc hc u1 u2)))
            funext j
            by_cases hji : j = i
            · subst hji
              simp only [rezkPrism, mk1, ↓reduceDIte]
              refine Prod.ext ?_ ?_
              · apply simplexMap_ext; intro s
                change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j face0Map j).toFun s)).val =
                  ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j face1Map j).toFun s)).val
                rw [castSimplexMap_left (updateDim_self w j 1), castSimplexMap_left (updateDim_self w j 1)]
                have hL := singleDirMapBetween_self_val w j face0Map s
                have hR := singleDirMapBetween_self_val w j face1Map s
                simp only [edgeMap1]; rw [hL, hR]; simp only [face0Map, face1Map, Nat.one_ne_zero, ↓reduceIte]
              · funext s
                have hL := singleDirMapBetween_self_val w j face0Map s
                have hR := singleDirMapBetween_self_val w j face1Map s
                dsimp only; rw [hL, hR]; simp only [face0Map, face1Map, Nat.one_ne_zero, ↓reduceIte]
            · simp only [rezkPrism, mk1, hji, ↓reduceDIte]
              refine Prod.ext ?_ ?_
              · apply simplexMap_ext; intro s
                change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i face0Map j).toFun s)).val =
                  ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i face1Map j).toFun s)).val
                rw [castSimplexMap_left (updateDim_ne w hji 1), castSimplexMap_left (updateDim_ne w hji 1)]
                congr 1; congr 1; apply Fin.ext
                rw [singleDirMapBetween_ne_val w hji, singleDirMapBetween_ne_val w hji]
              · funext s; exact congrArg (p j).2 (Fin.ext (by
                  rw [singleDirMapBetween_ne_val w hji, singleDirMapBetween_ne_val w hji]))) =
          φ.toFun (updateDim w i 1) (mk1 a c (Nat.le_trans hab hbc) hc u0 u2) := by
      intro a b c hab hbc hc u0 u1 u2
      let p2 : (rezkPrism v q).obj (updateDim w i 2) := fun j =>
        if hji : j = i then
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 2 j = 2).symm ▸
            (hji ▸ triMap2 (v i) a b c hab hbc hc),
           fun s => if s.val = 0 then u0 else if s.val = 1 then u1 else u2)
        else
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 2 j = w j).symm ▸ (p j).1,
           fun s => (p j).2 ⟨s.val, by have := s.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
      have h2 := segComp_of_simplex2 X w i (φ.toFun (updateDim w i 2) p2)
      have h02 : X.map (singleDirMapBetween w i edge2Map1) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mk1 a c (Nat.le_trans hab hbc) hc u0 u2) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [rezkPrism, p2, mk1, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map1 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map1 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', ↓reduceIte]
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', hs0, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map1 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', ↓reduceIte]
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        · simp only [rezkPrism, p2, mk1, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map1 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map1 s)
          · funext s; exact congrArg (p j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map1 s))
      have h01 : X.map (singleDirMapBetween w i edge2Map2) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mk1 a b hab (by omega) u0 u1) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [rezkPrism, p2, mk1, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map2 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map2 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', ↓reduceIte]
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', hs0, Nat.one_ne_zero, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map2 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', ↓reduceIte]
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', Nat.one_ne_zero, ↓reduceIte]
        · simp only [rezkPrism, p2, mk1, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map2 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map2 s)
          · funext s; exact congrArg (p j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map2 s))
      have h12 : X.map (singleDirMapBetween w i edge2Map0) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mk1 b c hbc hc u1 u2) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [rezkPrism, p2, mk1, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map0 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map0 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', Nat.one_ne_zero, ↓reduceIte]
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', hs0, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map0 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', Nat.one_ne_zero, ↓reduceIte]
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢
              simp only [hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        · simp only [rezkPrism, p2, mk1, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map0 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map0 s)
          · funext s; exact congrArg (p j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map0 s))
      exact (segComp_congr X w i h01.symm h12.symm _ _).trans (h2.symm.trans h02)
    have hchain : ∀ (a d : Nat) (hd : a + d ≤ v i) (u : Fin (q + 1)),
        segChain hv t w p a d hd u = φ.toFun (updateDim w i 1) (mk1 a (a + d) (by omega) hd u u) := by
      intro a d
      induction d with
      | zero =>
        intro hd u
        change segS0 X.toMultiSSet w i (segVert hv t w p a hd u) =
          φ.toFun (updateDim w i 1) (mk1 a a (Nat.le_refl a) hd u u)
        rw [← segVertEdge_refl hv t w p a hd u, hvedge a hd u u]
      | succ d ih =>
        intro hd u
        exact (segComp_congr X w i (ih (by omega) u) (hstep (a + d) (by omega) u u) _ _).trans
          (hphi_comp a (a + d) (a + d + 1) (by omega) (by omega) hd u u u)
    have hrecon : ∀ (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (u u' : Fin (q + 1)),
        reconEdge hv t w p a b hab hb u u' = φ.toFun (updateDim w i 1) (mk1 a b hab hb u u') := by
      intro a b hab hb u u'
      have hab' : a + (b - a) = b := by omega
      have hc : segChain hv t w p a (b - a) (by omega) u' = φ.toFun (updateDim w i 1) (mk1 a b hab hb u' u') := by
        have h1 := hchain a (b - a) (by omega) u'
        have haux : ∀ (b' : Nat) (hb' : b' = b) (hab1 : a ≤ b') (hb1 : b' ≤ v i),
            mk1 a b' hab1 hb1 u' u' = mk1 a b hab hb u' u' := by
          intro b' hb' _ _; subst hb'; rfl
        exact h1.trans (congrArg (φ.toFun (updateDim w i 1)) (haux _ hab' _ _))
      exact (segComp_congr X w i (hvedge a (by omega) u u') hc _ _).trans
        (hphi_comp a a b (Nat.le_refl a) hab hb u u' u')
    change reconSimplex hv t w p = φ.toFun w p
    by_cases hw0 : w i = 0
    · simp only [reconSimplex, hw0, ↓reduceDIte, hvert]
      have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (pu : (rezkPrism v q).obj u),
          (∀ j s, ((pu j).1.toFun s).val = ((p j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
          (∀ j s, (pu j).2 s = (p j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
          hu ▸ φ.toFun u pu = φ.toFun w p := by
        intro u hu pu h1 h2; subst hu
        exact congrArg (φ.toFun u) (funext fun j => Prod.ext (simplexMap_ext (h1 j)) (funext (h2 j)))
      apply hcast _ (updateDim_same w i 0 hw0)
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [↓reduceDIte]
          rw [castSimplexMap_left (updateDim_self w j 0)]
          have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          simp only [constSimplexMap, hs0]
        · simp only [hji, ↓reduceDIte]
          exact castSimplexMap_left (updateDim_ne w hji 0) (p j).1 s
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [↓reduceDIte]
          have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          simp only [hs0]
        · simp only [hji, ↓reduceDIte]
    · by_cases hw1 : w i = 1
      · rw [reconSimplex, dif_neg hw0, dif_pos hw1, hrecon]
        have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (pu : (rezkPrism v q).obj u),
            (∀ j s, ((pu j).1.toFun s).val = ((p j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
            (∀ j s, (pu j).2 s = (p j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
            hu ▸ φ.toFun u pu = φ.toFun w p := by
          intro u hu pu h1 h2; subst hu
          exact congrArg (φ.toFun u) (funext fun j => Prod.ext (simplexMap_ext (h1 j)) (funext (h2 j)))
        apply hcast _ (updateDim_same w i 1 hw1)
        · intro j s
          by_cases hji : j = i
          · subst hji; simp only [mk1, ↓reduceDIte]
            rw [castSimplexMap_left (updateDim_self w j 1)]
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [edgeMap1, h0, ↓reduceIte]
            · simp only [edgeMap1, h1, Nat.one_ne_zero, ↓reduceIte]
          · simp only [mk1, hji, ↓reduceDIte]
            exact castSimplexMap_left (updateDim_ne w hji 1) (p j).1 s
        · intro j s
          by_cases hji : j = i
          · subst hji; simp only [mk1, ↓reduceDIte]
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [h0, ↓reduceIte]
            · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
          · simp only [mk1, hji, ↓reduceDIte]
      · have hge2 : 2 ≤ w i := by omega
        rw [reconSimplex, dif_neg hw0, dif_neg hw1]
        rw [← X.segal_left_inv w i hge2 (φ.toFun w p)]
        congr 1
        apply spineTuple_ext; intro ⟨k, hk⟩
        dsimp only
        rw [hrecon]
        change φ.toFun (updateDim w i 1) _ = X.map (singleDirMapFrom w i (spineMap (w i) ⟨k, hk⟩)) (φ.toFun w p)
        rw [← φ.nat]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [rezkPrism, mk1, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_self w j 1)]
            have hR := singleDirMapFrom_self_val w j (spineMap (w j) ⟨k, hk⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [spineMap, h0, ↓reduceIte] at hR
              simp only [edgeMap1, h0, ↓reduceIte]
              congr 1; congr 1; exact (Fin.ext hR).symm
            · simp only [spineMap, h1, Nat.one_ne_zero, ↓reduceIte] at hR
              simp only [edgeMap1, h1, Nat.one_ne_zero, ↓reduceIte]
              congr 1; congr 1; exact (Fin.ext hR).symm
          · funext s
            have hR := singleDirMapFrom_self_val w j (spineMap (w j) ⟨k, hk⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [spineMap, h0, ↓reduceIte] at hR
              dsimp only; simp only [h0, ↓reduceIte]; exact congrArg (p j).2 (Fin.ext hR).symm
            · simp only [spineMap, h1, Nat.one_ne_zero, ↓reduceIte] at hR
              dsimp only; simp only [h1, Nat.one_ne_zero, ↓reduceIte]; exact congrArg (p j).2 (Fin.ext hR).symm
        · simp only [rezkPrism, mk1, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact (Fin.ext (singleDirMapFrom_ne_val w hji _ s)).symm
          · funext s; exact congrArg (p j).2 (Fin.ext (singleDirMapFrom_ne_val w hji _ s)).symm
  · -- Right inverse: `segalSpineMap ... (reconHom hv t) = t`
    intro t
    apply spineTuple_ext; intro ⟨k, hk⟩
    apply multiSSetHom_ext; intro w p
    let pk : (rezkPrism v q).obj w := fun j =>
      (SimplexMap.comp (singleDirMapFrom v i (spineMap (v i) ⟨k, hk⟩) j) (p j).1, (p j).2)
    let mkSlice1 : ∀ (m : Nat), SimplexMap m 1 → (Fin (m + 1) → Fin (q + 1)) →
        (rezkPrism (updateDim v i 1) q).obj (updateDim w i m) := fun m σi βi j =>
      if hji : j = i then
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i m j = m).symm ▸
         ((by simp only [updateDim, hji, ↓reduceIte] : updateDim v i 1 j = 1).symm ▸ σi),
         fun t => βi ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (by simp only [updateDim, hji, ↓reduceIte]))⟩)
      else
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i m j = w j).symm ▸ (p j).1,
         fun t => (p j).2 ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (by simp only [updateDim, hji, ↓reduceIte]))⟩)
    have hpk_other : ∀ (m : Nat) (σi : SimplexMap m 1) (βi : Fin (m + 1) → Fin (q + 1)),
        mkPrismSlice i m pk σi βi = mkSlice1 m σi βi := by
      intro m σi βi; funext j
      by_cases hji : j = i
      · subst hji; simp only [mkPrismSlice, mkSlice1, ↓reduceDIte]
      · simp only [mkPrismSlice, mkSlice1, pk, hji, ↓reduceDIte]
        refine Prod.ext ?_ rfl
        apply simplexMap_ext; intro s
        rw [castSimplexMap_toFun (updateDim_ne w hji m) (updateDim_ne v hji 1),
            castSimplexMap_left (updateDim_ne w hji m)]
        exact singleDirMapFrom_ne_val v hji _ _
    have hval_i : ∀ (s : Fin (w i + 1)),
        ((pk i).1.toFun s).val = if ((p i).1.toFun s).val = 0 then k else k + 1 := by
      intro s
      change ((singleDirMapFrom v i (spineMap (v i) ⟨k, hk⟩) i).toFun ((p i).1.toFun s)).val = _
      rw [singleDirMapFrom_self_val]
      simp only [spineMap]; split <;> rfl
    have hval_i_bound : ∀ (s : Fin (w i + 1)), ((p i).1.toFun s).val = 0 ∨ ((p i).1.toFun s).val = 1 := by
      intro s; have hlt := Nat.lt_of_lt_of_eq ((p i).1.toFun s).isLt (congrArg (· + 1) (updateDim_self v i 1)); omega
    have hre : ∀ (r s : Fin (w i + 1)) (hrs : r.val ≤ s.val),
        reconEdge hv t w pk ((pk i).1.toFun r).val ((pk i).1.toFun s).val
          ((pk i).1.mono r s hrs) (Nat.lt_succ_iff.mp ((pk i).1.toFun s).isLt)
          ((pk i).2 r) ((pk i).2 s) =
        (t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
          (mkSlice1 1
            (edgeMap1 1 ((p i).1.toFun r).val ((p i).1.toFun s).val
              ((p i).1.mono r s hrs) (by have := Nat.lt_of_lt_of_eq ((p i).1.toFun s).isLt (congrArg (· + 1) (updateDim_self v i 1)); omega))
            (fun t' => if t'.val = 0 then (p i).2 r else (p i).2 s)) := by
      intro r s hrs
      have hmono := (p i).1.mono r s hrs
      rcases hval_i_bound r with hr0 | hr1 <;> rcases hval_i_bound s with hs0 | hs1
      · have hpk_r : ((pk i).1.toFun r).val = k := by rw [hval_i r, hr0]; rfl
        have hpk_s : ((pk i).1.toFun s).val = k := by rw [hval_i s, hs0]; rfl
        have heq : reconEdge hv t w pk ((pk i).1.toFun r).val ((pk i).1.toFun s).val
            ((pk i).1.mono r s hrs) (Nat.lt_succ_iff.mp ((pk i).1.toFun s).isLt)
            ((pk i).2 r) ((pk i).2 s) =
            segVertEdge hv t w pk k (by omega) ((pk i).2 r) ((pk i).2 s) := by
          simpa only [hpk_r, hpk_s] using reconEdge_diag hv t w pk k (by omega) ((pk i).2 r) ((pk i).2 s)
        rw [heq]
        simp only [segVertEdge, hk, ↓reduceDIte, hpk_other]
        refine congrArg (fun σ => (t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
          (mkSlice1 1 σ (fun t' => if t'.val = 0 then (p i).2 r else (p i).2 s))) (simplexMap_ext fun ⟨t', ht'⟩ => ?_)
        match t', ht' with
        | 0, _ => simp only [constDelta1, edgeMap1, hr0, ↓reduceIte, Bool.false_eq_true]
        | 1, _ => simp only [constDelta1, edgeMap1, hs0, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
      · have hpk_r : ((pk i).1.toFun r).val = k := by rw [hval_i r, hr0]; rfl
        have hpk_s : ((pk i).1.toFun s).val = k + 1 := by rw [hval_i s, hs1]; rfl
        have heq : reconEdge hv t w pk ((pk i).1.toFun r).val ((pk i).1.toFun s).val
            ((pk i).1.mono r s hrs) (Nat.lt_succ_iff.mp ((pk i).1.toFun s).isLt)
            ((pk i).2 r) ((pk i).2 s) =
            segStepEdge t w pk k hk ((pk i).2 r) ((pk i).2 s) := by
          simpa only [hpk_r, hpk_s] using reconEdge_step hv t w pk k hk ((pk i).2 r) ((pk i).2 s)
        rw [heq]
        simp only [segStepEdge, hpk_other]
        refine congrArg (fun σ => (t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
          (mkSlice1 1 σ (fun t' => if t'.val = 0 then (p i).2 r else (p i).2 s))) (simplexMap_ext fun ⟨t', ht'⟩ => ?_)
        match t', ht' with
        | 0, _ => simp only [SimplexMap.id, edgeMap1, hr0, ↓reduceIte]
        | 1, _ => simp only [SimplexMap.id, edgeMap1, hs1, Nat.one_ne_zero, ↓reduceIte]
      · omega
      · have hpk_r : ((pk i).1.toFun r).val = k + 1 := by rw [hval_i r, hr1]; rfl
        have hpk_s : ((pk i).1.toFun s).val = k + 1 := by rw [hval_i s, hs1]; rfl
        have heq : reconEdge hv t w pk ((pk i).1.toFun r).val ((pk i).1.toFun s).val
            ((pk i).1.mono r s hrs) (Nat.lt_succ_iff.mp ((pk i).1.toFun s).isLt)
            ((pk i).2 r) ((pk i).2 s) =
            segVertEdge hv t w pk (k + 1) (by omega) ((pk i).2 r) ((pk i).2 s) := by
          simpa only [hpk_r, hpk_s] using reconEdge_diag hv t w pk (k + 1) (by omega) ((pk i).2 r) ((pk i).2 s)
        rw [heq, ← segVertEdge_compat_pred hv t w pk k hk ((pk i).2 r) ((pk i).2 s), hpk_other]
        refine congrArg (fun σ => (t.edge ⟨k, hk⟩).toFun (updateDim w i 1)
          (mkSlice1 1 σ (fun t' => if t'.val = 0 then (p i).2 r else (p i).2 s))) (simplexMap_ext fun ⟨t', ht'⟩ => ?_)
        match t', ht' with
        | 0, _ => simp only [constDelta1, edgeMap1, hr1, ↓reduceIte]
        | 1, _ => simp only [constDelta1, edgeMap1, hs1, Nat.one_ne_zero, ↓reduceIte]
    change reconSimplex hv t w pk = (t.edge ⟨k, hk⟩).toFun w p
    by_cases hw0 : w i = 0
    · simp only [reconSimplex, hw0, ↓reduceDIte]
      have hvr : segVert hv t w pk ((pk i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).val
          (Nat.lt_succ_iff.mp ((pk i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).isLt)
          ((pk i).2 ⟨0, Nat.zero_lt_succ _⟩) =
          (t.edge ⟨k, hk⟩).toFun (updateDim w i 0)
            (mkSlice1 0
              (if ((p i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).val = 0 then face1Map else face0Map)
              (fun _ => (p i).2 ⟨0, Nat.zero_lt_succ _⟩)) := by
        rcases hval_i_bound ⟨0, Nat.zero_lt_succ _⟩ with h0 | h1
        · have hpk0 : ((pk i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).val = k := by rw [hval_i, h0]; rfl
          simp only [hpk0, h0, ↓reduceIte, segVert, hk, ↓reduceDIte, hpk_other]; rfl
        · have hpk0 : ((pk i).1.toFun ⟨0, Nat.zero_lt_succ _⟩).val = k + 1 := by rw [hval_i, h1]; rfl
          simp only [hpk0, h1, Nat.one_ne_zero, ↓reduceIte]
          rw [← segVert_compat_pred hv t w pk k hk ((pk i).2 ⟨0, Nat.zero_lt_succ _⟩), hpk_other]
      rw [hvr]
      have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (pu : (rezkPrism (updateDim v i 1) q).obj u),
          (∀ j s, ((pu j).1.toFun s).val = ((p j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
          (∀ j s, (pu j).2 s = (p j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
          hu ▸ (t.edge ⟨k, hk⟩).toFun u pu = (t.edge ⟨k, hk⟩).toFun w p := by
        intro u hu pu h1 h2; subst hu
        exact congrArg ((t.edge ⟨k, hk⟩).toFun u) (funext fun j => Prod.ext (simplexMap_ext (h1 j)) (funext (h2 j)))
      apply hcast _ (updateDim_same w i 0 hw0)
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [mkSlice1, ↓reduceDIte]
          rw [castSimplexMap_toFun (updateDim_self w j 0) (updateDim_self v j 1)]
          have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          have hfin : (⟨s.val, Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (by rw [updateDim_self, hw0]))⟩ : Fin (w j + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hs0
          rw [hfin]
          rcases hval_i_bound ⟨0, Nat.zero_lt_succ _⟩ with h0 | h1
          · simp only [h0, ↓reduceIte, face1Map]
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte, face0Map]
        · simp only [mkSlice1, hji, ↓reduceDIte]
          exact castSimplexMap_left (updateDim_ne w hji 0) (p j).1 s
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [mkSlice1, ↓reduceDIte]
          have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          simp only [hs0]
        · simp only [mkSlice1, hji, ↓reduceDIte]
    · by_cases hw1 : w i = 1
      · rw [reconSimplex, dif_neg hw0, dif_pos hw1]
        rw [hre ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)]
        have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (pu : (rezkPrism (updateDim v i 1) q).obj u),
            (∀ j s, ((pu j).1.toFun s).val = ((p j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
            (∀ j s, (pu j).2 s = (p j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
            hu ▸ (t.edge ⟨k, hk⟩).toFun u pu = (t.edge ⟨k, hk⟩).toFun w p := by
          intro u hu pu h1 h2; subst hu
          exact congrArg ((t.edge ⟨k, hk⟩).toFun u) (funext fun j => Prod.ext (simplexMap_ext (h1 j)) (funext (h2 j)))
        apply hcast _ (updateDim_same w i 1 hw1)
        · intro j s
          by_cases hji : j = i
          · subst hji; simp only [mkSlice1, ↓reduceDIte]
            rw [castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1)]
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [edgeMap1, h0, ↓reduceIte]
            · simp only [edgeMap1, h1, Nat.one_ne_zero, ↓reduceIte]
          · simp only [mkSlice1, hji, ↓reduceDIte]
            exact castSimplexMap_left (updateDim_ne w hji 1) (p j).1 s
        · intro j s
          by_cases hji : j = i
          · subst hji; simp only [mkSlice1, ↓reduceDIte]
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [h0, ↓reduceIte]
            · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
          · simp only [mkSlice1, hji, ↓reduceDIte]
      · have hge2 : 2 ≤ w i := by omega
        rw [reconSimplex, dif_neg hw0, dif_neg hw1]
        rw [← X.segal_left_inv w i hge2 ((t.edge ⟨k, hk⟩).toFun w p)]
        congr 1
        apply spineTuple_ext; intro ⟨r, hr⟩
        dsimp only
        rw [hre ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (Nat.le_succ r)]
        change (t.edge ⟨k, hk⟩).toFun (updateDim w i 1) _ =
          X.map (singleDirMapFrom w i (spineMap (w i) ⟨r, hr⟩)) ((t.edge ⟨k, hk⟩).toFun w p)
        rw [← (t.edge ⟨k, hk⟩).nat]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji
          simp only [rezkPrism, mkSlice1, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_toFun (updateDim_self w j 1) (updateDim_self v j 1)]
            have hR := singleDirMapFrom_self_val w j (spineMap (w j) ⟨r, hr⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [spineMap, h0, ↓reduceIte] at hR
              simp only [edgeMap1, h0, ↓reduceIte]; congr 1; congr 1; exact (Fin.ext hR).symm
            · simp only [spineMap, h1, Nat.one_ne_zero, ↓reduceIte] at hR
              simp only [edgeMap1, h1, Nat.one_ne_zero, ↓reduceIte]; congr 1; congr 1; exact (Fin.ext hR).symm
          · funext s
            have hR := singleDirMapFrom_self_val w j (spineMap (w j) ⟨r, hr⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1
            · simp only [spineMap, h0, ↓reduceIte] at hR
              dsimp only; simp only [h0, ↓reduceIte]; exact congrArg (p j).2 (Fin.ext hR).symm
            · simp only [spineMap, h1, Nat.one_ne_zero, ↓reduceIte] at hR
              dsimp only; simp only [h1, Nat.one_ne_zero, ↓reduceIte]; exact congrArg (p j).2 (Fin.ext hR).symm
        · simp only [rezkPrism, mkSlice1, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact (Fin.ext (singleDirMapFrom_ne_val w hji _ s)).symm
          · funext s; exact congrArg (p j).2 (Fin.ext (singleDirMapFrom_ne_val w hji _ s)).symm

/-! ### 5. Part 2: Walking Isomorphism in Direction `i₀` (Necessity & Independence) -/

private theorem walkingIsoInDir_segal (n : Nat) (i₀ : Fin n) :
    IsStrictNFoldSegalSpace (constSpace (walkingIsoInDir n i₀)) := by
  intro v i q hv
  by_cases hi : i = i₀
  · subst hi
    let inv : SpineTuple (constSpace (walkingIsoInDir n i)) v i q →
        (constSpace (walkingIsoInDir n i)).obj v q := fun t r =>
      if hr : r.val < v i then
        t.edge ⟨r.val, hr⟩ ⟨0, by rw [updateDim_self]; omega⟩
      else
        t.edge ⟨v i - 1, by omega⟩ ⟨1, by rw [updateDim_self]; omega⟩
    refine ⟨inv, ?_, ?_⟩
    · intro α; funext r
      by_cases hr : r.val < v i
      · simp only [inv, segalSpineMap, constSpace, walkingIsoInDir, hr, ↓reduceDIte]
        congr 1; apply Fin.ext
        exact singleDirMapFrom_self_val v i (spineMap (v i) ⟨r.val, hr⟩) ⟨0, by rw [updateDim_self]; omega⟩
      · simp only [inv, segalSpineMap, constSpace, walkingIsoInDir, hr, ↓reduceDIte]
        congr 1; apply Fin.ext
        have h1 := singleDirMapFrom_self_val v i (spineMap (v i) ⟨v i - 1, by omega⟩) ⟨1, by rw [updateDim_self]; omega⟩
        rw [h1]; simp only [spineMap, Nat.one_ne_zero, ↓reduceIte]
        have hrl : r.val < v i + 1 := r.isLt
        omega
    · intro t
      apply spineTuple_ext; intro ⟨k, hk⟩
      funext s
      have hs : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
      have hsp := singleDirMapFrom_self_val v i (spineMap (v i) ⟨k, hk⟩) s
      simp only [segalSpineMap, constSpace, walkingIsoInDir]
      rcases hs with h0 | h1
      · have hsp0 : ((singleDirMapFrom v i (spineMap (v i) ⟨k, hk⟩) i).toFun s).val = k := by
          rw [hsp]; simp only [spineMap, h0, ↓reduceIte]
        simp only [inv, hsp0, hk, ↓reduceDIte]
        exact congrArg (t.edge ⟨k, hk⟩) (Fin.ext h0.symm)
      · have hsp1 : ((singleDirMapFrom v i (spineMap (v i) ⟨k, hk⟩) i).toFun s).val = k + 1 := by
          rw [hsp]; simp only [spineMap, h1, Nat.one_ne_zero, ↓reduceIte]
        by_cases hk1 : k + 1 < v i
        · simp only [inv, hsp1, hk1, ↓reduceDIte]
          have hc := congrArg (fun f => f ⟨0, by rw [updateDim_self]; omega⟩) (t.compat k hk1)
          simp only [constSpace, walkingIsoInDir] at hc
          have hL : (singleDirMapBetween v i face0Map i).toFun ⟨0, by rw [updateDim_self]; omega⟩ =
              ⟨1, by rw [updateDim_self]; omega⟩ := Fin.ext (singleDirMapBetween_self_val v i face0Map _)
          have hR : (singleDirMapBetween v i face1Map i).toFun ⟨0, by rw [updateDim_self]; omega⟩ =
              ⟨0, by rw [updateDim_self]; omega⟩ := Fin.ext (singleDirMapBetween_self_val v i face1Map _)
          rw [hL, hR] at hc
          exact hc.symm.trans (congrArg (t.edge ⟨k, hk⟩) (Fin.ext h1.symm))
        · have hkeq : (⟨v i - 1, by omega⟩ : Fin (v i)) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          simp only [inv, hsp1, hk1, ↓reduceDIte, hkeq]
          exact congrArg (t.edge ⟨k, hk⟩) (Fin.ext h1.symm)
  · have hne : i₀ ≠ i := Ne.symm hi
    have hu : updateDim v i 1 i₀ = v i₀ := updateDim_ne v hne 1
    let inv : SpineTuple (constSpace (walkingIsoInDir n i₀)) v i q →
        (constSpace (walkingIsoInDir n i₀)).obj v q := fun t r =>
      t.edge ⟨0, by omega⟩ ⟨r.val, by rw [hu]; exact r.isLt⟩
    refine ⟨inv, ?_, ?_⟩
    · intro α; funext r
      simp only [inv, segalSpineMap, constSpace, walkingIsoInDir]
      congr 1; exact Fin.ext (singleDirMapFrom_ne_val v hne _ _)
    · intro t
      have hconst : ∀ (k : Nat) (hk : k < v i), t.edge ⟨k, hk⟩ = t.edge ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hc := t.compat k hk
          have heq : t.edge ⟨k, by omega⟩ = t.edge ⟨k + 1, hk⟩ := by
            funext r
            let r0 : Fin (updateDim v i 0 i₀ + 1) :=
              ⟨r.val, by rw [updateDim_ne v hne 0]; exact Nat.lt_of_lt_of_eq r.isLt (congrArg (· + 1) hu)⟩
            have hcr := congrArg (fun f => f r0) hc
            simp only [constSpace, walkingIsoInDir] at hcr
            have hL : (singleDirMapBetween v i face0Map i₀).toFun r0 = r :=
              Fin.ext (singleDirMapBetween_ne_val v hne face0Map r0)
            have hR : (singleDirMapBetween v i face1Map i₀).toFun r0 = r :=
              Fin.ext (singleDirMapBetween_ne_val v hne face1Map r0)
            rw [hL, hR] at hcr
            exact hcr
          exact heq.symm.trans (ih (by omega))
      apply spineTuple_ext; intro ⟨k, hk⟩
      rw [hconst k hk]
      funext r
      simp only [segalSpineMap, constSpace, walkingIsoInDir, inv]
      exact congrArg (t.edge ⟨0, by omega⟩) (Fin.ext (singleDirMapFrom_ne_val v hne _ r))

private theorem walkingIsoInDir_complete_other (n : Nat) (i₀ j : Fin n) (hji : j ≠ i₀) :
    IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) j := by
  intro v
  have hne : i₀ ≠ j := Ne.symm hji
  let A := spaceAt (constSpace (walkingIsoInDir n i₀)) (updateDim v j 0)
  let B := isoMapSpace (constSpace (walkingIsoInDir n i₀)) v j
  let f := constIsoProbe (constSpace (walkingIsoInDir n i₀)) v j
  let g : SSetHom B A :=
    { toFun := fun _ P => P.atDeg 0 (fun _ => false)
      nat := fun _ _ => rfl }
  refine ⟨g, ?_, ?_⟩
  · have hgf : SSetHom.comp g f = SSetHom.id A := by
      apply sSetHom_ext; intro q x
      funext r
      simp only [f, g, SSetHom.comp, SSetHom.id, constIsoProbe, constSpace, walkingIsoInDir]
      congr 1; exact Fin.ext (singleDirMapBetween_ne_val v hne (degen0Map 0) r)
    rw [hgf]
    exact ⟨constHomotopy (SSetHom.id A)⟩
  · have hfg : SSetHom.comp f g = SSetHom.id B := by
      apply sSetHom_ext; intro q P
      apply isoProbe_ext; intro m α
      let γ : Fin (m + 2) → Bool := fun t => if ht : t.val = 0 then false else α ⟨t.val - 1, by omega⟩
      let inc0 : SimplexMap 0 (m + 1) := constSimplexMap 0 (m + 1) ⟨0, Nat.zero_lt_succ _⟩
      let shift : SimplexMap m (m + 1) :=
        { toFun := fun t => ⟨t.val + 1, by omega⟩
          mono := fun _ _ h => Nat.add_le_add_right h 1 }
      have h0 := P.nat inc0 γ
      have hS := P.nat shift γ
      have hγ0 : (fun t => γ (inc0.toFun t)) = fun _ => false := by funext t; rfl
      have hγS : (fun t => γ (shift.toFun t)) = α := by
        funext ⟨t, ht⟩
        have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
        have hsub : t + 1 - 1 = t := by omega
        simp only [γ, shift, hne0, ↓reduceDIte, hsub]
      rw [hγ0] at h0
      rw [hγS] at hS
      funext r
      have hrlt : r.val < updateDim v j 0 i₀ + 1 := by
        have h1 := Nat.lt_of_lt_of_eq r.isLt (congrArg (· + 1) (updateDim_ne v hne m)); rw [updateDim_ne v hne 0]; exact h1
      have h0r := congrArg (fun fn => fn ⟨r.val, hrlt⟩) h0
      have hSr := congrArg (fun fn => fn r) hS
      simp only [constSpace, walkingIsoInDir] at h0r hSr
      change P.atDeg 0 (fun _ => false) ((singleDirMapBetween v j (degen0Map m) i₀).toFun r) = P.atDeg m α r
      have hr1 : (singleDirMapBetween v j (degen0Map m) i₀).toFun r = ⟨r.val, hrlt⟩ :=
        Fin.ext (singleDirMapBetween_ne_val v hne (degen0Map m) r)
      rw [hr1, h0r, hSr]
      exact congrArg (P.atDeg (m + 1) γ) (Fin.ext (by
        rw [singleDirMapBetween_ne_val v hne inc0, singleDirMapBetween_ne_val v hne shift]))
    rw [hfg]
    exact ⟨constHomotopy (SSetHom.id B)⟩

private theorem walkingIsoInDir_not_complete_self (n : Nat) (i₀ : Fin n) :
    ¬ IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) i₀ := by
  intro hcomp
  let v : Fin n → Nat := fun _ => 0
  rcases hcomp v with ⟨g, _, ⟨H⟩⟩
  let f := constIsoProbe (constSpace (walkingIsoInDir n i₀)) v i₀
  let B := isoMapSpace (constSpace (walkingIsoInDir n i₀)) v i₀
  have hB : ∀ {q' q : Nat} (θ : SimplexMap q' q) (P : B.obj q),
      B.map θ P = B.map (degen0Map q') (B.map (constSimplexMap 0 q ⟨0, Nat.zero_lt_succ q⟩) P) := by
    intro q' q θ P
    apply isoProbe_ext; intro m α; funext t
    simp only [B, isoMapSpace, constSpace, walkingIsoInDir, SimplexMap.id]
  let Pid : IsoProbe (constSpace (walkingIsoInDir n i₀)) v i₀ 0 :=
    { atDeg := fun m α t => α ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (updateDim_self _ _ _))⟩
      nat := fun {m' m} s α => by
        funext t
        simp only [constSpace, walkingIsoInDir]
        congr 1; exact (Fin.ext (singleDirMapBetween_self_val v i₀ s t)).symm }
  have heq := homotopy_eq_of_const_target hB H Pid
  have h1 := congrArg (fun (P : IsoProbe _ v i₀ 0) => P.atDeg 1 (fun t => t.val == 1)) heq
  have h0 := congrArg (fun fn => fn ⟨0, by rw [updateDim_self]; omega⟩) h1
  have h1' := congrArg (fun fn => fn ⟨1, by rw [updateDim_self]; omega⟩) h1
  simp only [SSetHom.comp, SSetHom.id, constIsoProbe, constSpace, walkingIsoInDir] at h0 h1'
  have hc0 : (singleDirMapBetween v i₀ (degen0Map 1) i₀).toFun ⟨0, by rw [updateDim_self]; omega⟩ =
      (singleDirMapBetween v i₀ (degen0Map 1) i₀).toFun ⟨1, by rw [updateDim_self]; omega⟩ := by
    apply Fin.ext
    rw [singleDirMapBetween_self_val, singleDirMapBetween_self_val]; rfl
  have heq_const : (g.toFun 0 Pid) ((singleDirMapBetween v i₀ (degen0Map 1) i₀).toFun ⟨0, by rw [updateDim_self]; omega⟩) =
      (g.toFun 0 Pid) ((singleDirMapBetween v i₀ (degen0Map 1) i₀).toFun ⟨1, by rw [updateDim_self]; omega⟩) :=
    congrArg (g.toFun 0 Pid) hc0
  exact Bool.false_ne_true (h0.symm.trans (heq_const.trans h1'))

/-! ### 6. Part 3: Idempotent Localization / Fibrant Replacement -/

private theorem complete_isoProbe_const {n : Nat} (X : MultiSSet n) (i : Fin n)
    (hcomp : IsCompleteAtSpace (constSpace X) i) (u : Fin n → Nat)
    (P : IsoProbe (constSpace X) u i 0) (m : Nat) (α : Fin (m + 1) → Bool) :
    P.atDeg m α = X.map (singleDirMapBetween u i (degen0Map m)) (P.atDeg 0 (fun _ => false)) := by
  rcases hcomp u with ⟨g, _, ⟨H⟩⟩
  let B := isoMapSpace (constSpace X) u i
  have hB : ∀ {q' q : Nat} (θ : SimplexMap q' q) (Q : B.obj q),
      B.map θ Q = B.map (degen0Map q') (B.map (constSimplexMap 0 q ⟨0, Nat.zero_lt_succ q⟩) Q) := by
    intro q' q θ Q
    apply isoProbe_ext; intro m' α'
    simp only [B, isoMapSpace, constSpace, X.map_id]
  have heq := homotopy_eq_of_const_target hB H P
  have hm := congrArg (fun Q => Q.atDeg m α) heq
  have h0 := congrArg (fun Q => Q.atDeg 0 (fun _ => false)) heq
  change X.map (singleDirMapBetween u i (degen0Map m)) (g.toFun 0 P) = P.atDeg m α at hm
  change X.map (singleDirMapBetween u i (degen0Map 0)) (g.toFun 0 P) = P.atDeg 0 (fun _ => false) at h0
  have hd0 : degen0Map 0 = SimplexMap.id 0 := by apply simplexMap_ext; intro ⟨t, ht⟩; omega
  rw [hd0, singleDirMapBetween_id] at h0
  have h0' : g.toFun 0 P = P.atDeg 0 (fun _ => false) := (X.map_id (g.toFun 0 P)).symm.trans h0
  rw [← hm, h0']

private theorem complete_rezkPhi_indep_dir {n : Nat} (X : StrictNFoldSegalSet n)
    (i : Fin n) (hcomp : IsCompleteAtSpace (constSpace X.toMultiSSet) i)
    (v : Fin n → Nat) (q : Nat) (φ : (RezkComp X.toMultiSSet).obj v q)
    (w : Fin n → Nat) (p1 p2 : (rezkPrism v q).obj w)
    (hσ : ∀ j : Fin n, (p1 j).1 = (p2 j).1)
    (hβ : ∀ j : Fin n, j ≠ i → (p1 j).2 = (p2 j).2) :
    φ.toFun w p1 = φ.toFun w p2 := by
  let mkConst := fun (m : Nat) (a : Fin (v i + 1)) (βi : Fin (m + 1) → Fin (q + 1)) =>
    (fun j =>
      if hji : j = i then
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i m j = m).symm ▸
          (hji ▸ constSimplexMap m (v i) a),
         fun t => βi ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
      else
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i m j = w j).symm ▸ (p1 j).1,
         fun t => (p1 j).2 ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
    : (rezkPrism v q).obj (updateDim w i m))
  have hconst_iso : ∀ (a : Fin (v i + 1)) (c1 c2 : Fin (q + 1)) (m : Nat) (α : Fin (m + 1) → Bool),
      φ.toFun (updateDim w i m) (mkConst m a (fun t => if α t then c2 else c1)) =
      X.map (singleDirMapBetween w i (degen0Map m))
        (φ.toFun (updateDim w i 0) (mkConst 0 a (fun _ => c1))) := by
    intro a c1 c2 m α
    let P : IsoProbe (constSpace X.toMultiSSet) w i 0 :=
      { atDeg := fun m' α' => φ.toFun (updateDim w i m') (mkConst m' a (fun t => if α' t then c2 else c1))
        nat := fun {m' m0} s α' => by
          refine Eq.trans (congrArg (φ.toFun (updateDim w i m')) ?_) (φ.nat (singleDirMapBetween w i s) _)
          funext j
          by_cases hji : j = i
          · subst hji
            simp only [rezkPrism, mkConst, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro t
              change ((_ : SimplexMap _ _).toFun t).val = ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j s j).toFun t)).val
              rw [castSimplexMap_left (updateDim_self w j m'), castSimplexMap_left (updateDim_self w j m0)]
              rfl
            · funext t
              have ht : (⟨((singleDirMapBetween w j s j).toFun t).val,
                  Nat.lt_of_lt_of_eq ((singleDirMapBetween w j s j).toFun t).isLt (congrArg (· + 1) (updateDim_self w j m0))⟩ : Fin (m0 + 1)) =
                  s.toFun ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (· + 1) (updateDim_self w j m'))⟩ :=
                Fin.ext (singleDirMapBetween_self_val w j s t)
              exact congrArg (fun b => if b then c2 else c1) (congrArg α' ht.symm)
          · simp only [rezkPrism, mkConst, hji, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro t
              change ((_ : SimplexMap _ _).toFun t).val = ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i s j).toFun t)).val
              rw [castSimplexMap_left (updateDim_ne w hji m'), castSimplexMap_left (updateDim_ne w hji m0)]
              congr 1; congr 1; exact (Fin.ext (singleDirMapBetween_ne_val w hji s t)).symm
            · funext t; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji s t)).symm }
    exact complete_isoProbe_const X.toMultiSSet i hcomp w P m α
  let mkEdge := fun (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (c d : Fin (q + 1)) =>
    (fun j =>
      if hji : j = i then
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 1 j = 1).symm ▸
          (hji ▸ edgeMap1 (v i) a b hab hb),
         fun t => if t.val = 0 then c else d)
      else
        ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 1 j = w j).symm ▸ (p1 j).1,
         fun t => (p1 j).2 ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
    : (rezkPrism v q).obj (updateDim w i 1))
  have hedge_indep : ∀ (a b : Nat) (hab : a ≤ b) (hb : b ≤ v i) (c1 d1 c2 d2 : Fin (q + 1)),
      φ.toFun (updateDim w i 1) (mkEdge a b hab hb c1 d1) =
        φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d2) := by
    intro a b hab hb c1 d1 c2 d2
    have hstep1 : φ.toFun (updateDim w i 1) (mkEdge a b hab hb c1 d1) =
        φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1) := by
      let p2 : (rezkPrism v q).obj (updateDim w i 2) := fun j =>
        if hji : j = i then
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 2 j = 2).symm ▸
            (hji ▸ triMap2 (v i) a a b (Nat.le_refl a) hab hb),
           fun t => if t.val = 0 then c1 else if t.val = 1 then c2 else d1)
        else
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 2 j = w j).symm ▸ (p1 j).1,
           fun t => (p1 j).2 ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
      have h2 := segComp_of_simplex2 X w i (φ.toFun (updateDim w i 2) p2)
      have h02 : X.map (singleDirMapBetween w i edge2Map1) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mkEdge a b hab hb c1 d1) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp only [rezkPrism, p2, mkEdge, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map1 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map1 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, edgeMap1, hv', ↓reduceIte]
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', hs0, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map1 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', ↓reduceIte]
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        · simp only [rezkPrism, p2, mkEdge, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map1 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map1 s)
          · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map1 s))
      have h12 : X.map (singleDirMapBetween w i edge2Map0) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp only [rezkPrism, p2, mkEdge, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map0 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map0 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, edgeMap1, hv', Nat.one_ne_zero, ↓reduceIte]
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', hs0, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map0 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', Nat.one_ne_zero, ↓reduceIte]
            · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢
              simp only [hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        · simp only [rezkPrism, p2, mkEdge, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map0 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map0 s)
          · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map0 s))
      have h01 : X.map (singleDirMapBetween w i edge2Map2) (φ.toFun (updateDim w i 2) p2) =
          segS0 X.toMultiSSet w i (segD1 X.toMultiSSet w i (φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1))) := by
        have h01_const : X.map (singleDirMapBetween w i edge2Map2) (φ.toFun (updateDim w i 2) p2) =
            φ.toFun (updateDim w i 1) (mkConst 1 ⟨a, by omega⟩ (fun t => if t.val == 1 then c2 else c1)) := by
          rw [← φ.nat]; congr 1; funext j
          by_cases hji : j = i
          · subst hji; simp only [rezkPrism, p2, mkConst, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map2 j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
              have hv' := singleDirMapBetween_self_val w j edge2Map2 s
              by_cases hs0 : s.val = 0
              · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, constSimplexMap, hv', ↓reduceIte]
              · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, constSimplexMap, hv', Nat.one_ne_zero, ↓reduceIte]
            · funext s
              have hv' := singleDirMapBetween_self_val w j edge2Map2 s
              have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
              rcases hsc with h0 | h1
              · simp only [edge2Map2, h0, ↓reduceIte] at hv' ⊢; simp only [hv', ↓reduceIte]; rfl
              · simp only [edge2Map2, h1, Nat.one_ne_zero, ↓reduceIte] at hv' ⊢; simp only [hv', Nat.one_ne_zero, ↓reduceIte]; rfl
          · simp only [rezkPrism, p2, mkConst, hji, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map2 j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
              congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map2 s)
            · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map2 s))
        rw [h01_const, hconst_iso ⟨a, by omega⟩ c1 c2 1 (fun t => t.val == 1)]
        have hc1c2 : φ.toFun (updateDim w i 0) (mkConst 0 ⟨a, by omega⟩ (fun _ => c1)) =
            φ.toFun (updateDim w i 0) (mkConst 0 ⟨a, by omega⟩ (fun _ => c2)) := by
          have h := hconst_iso ⟨a, by omega⟩ c1 c2 0 (fun _ => true)
          have hd0 : degen0Map 0 = SimplexMap.id 0 := by apply simplexMap_ext; intro ⟨t, ht⟩; omega
          rw [hd0, singleDirMapBetween_id, X.map_id] at h
          exact h.symm
        have hd1eq : segD1 X.toMultiSSet w i (φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1)) =
            φ.toFun (updateDim w i 0) (mkConst 0 ⟨a, by omega⟩ (fun _ => c2)) := by
          refine (φ.nat (singleDirMapBetween w i face1Map) _).symm.trans (congrArg (φ.toFun (updateDim w i 0)) ?_)
          funext j
          by_cases hji : j = i
          · subst hji; simp only [rezkPrism, mkEdge, mkConst, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j face1Map j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_self w j 1), castSimplexMap_left (updateDim_self w j 0)]
              have hv' := singleDirMapBetween_self_val w j face1Map s
              simp only [edgeMap1, constSimplexMap]; rw [hv']; simp only [face1Map, ↓reduceIte]
            · funext s
              have hv' := singleDirMapBetween_self_val w j face1Map s
              dsimp only; rw [hv']; simp only [face1Map, ↓reduceIte]
          · simp only [rezkPrism, mkEdge, mkConst, hji, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i face1Map j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_ne w hji 1), castSimplexMap_left (updateDim_ne w hji 0)]
              congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji face1Map s)
            · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji face1Map s))
        rw [hc1c2, ← hd1eq]; rfl
      exact h02.symm.trans (h2.trans ((segComp_congr X w i h01 h12 _ _).trans (segComp_id_left X w i _)))
    have hstep2 : φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d2) =
        φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1) := by
      let p2 : (rezkPrism v q).obj (updateDim w i 2) := fun j =>
        if hji : j = i then
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 2 j = 2).symm ▸
            (hji ▸ triMap2 (v i) a b b hab (Nat.le_refl b) hb),
           fun t => if t.val = 0 then c2 else if t.val = 1 then d1 else d2)
        else
          ((by simp only [updateDim, hji, ↓reduceIte] : updateDim w i 2 j = w j).symm ▸ (p1 j).1,
           fun t => (p1 j).2 ⟨t.val, by have := t.isLt; simp only [updateDim, hji, ↓reduceIte] at this; exact this⟩)
      have h2 := segComp_of_simplex2 X w i (φ.toFun (updateDim w i 2) p2)
      have h02 : X.map (singleDirMapBetween w i edge2Map1) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d2) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp only [rezkPrism, p2, mkEdge, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map1 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map1 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, edgeMap1, hv', ↓reduceIte]
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [triMap2, edgeMap1, hv', hs0, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map1 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', ↓reduceIte]
            · simp only [edge2Map1, hs0, ↓reduceIte] at hv' ⊢
              simp only [hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        · simp only [rezkPrism, p2, mkEdge, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map1 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map1 s)
          · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map1 s))
      have h01 : X.map (singleDirMapBetween w i edge2Map2) (φ.toFun (updateDim w i 2) p2) =
          φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1) := by
        rw [← φ.nat]; congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp only [rezkPrism, p2, mkEdge, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map2 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
            have hv' := singleDirMapBetween_self_val w j edge2Map2 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, edgeMap1, hv', ↓reduceIte]
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, edgeMap1, hv', hs0, Nat.one_ne_zero, ↓reduceIte]
          · funext s
            have hv' := singleDirMapBetween_self_val w j edge2Map2 s
            by_cases hs0 : s.val = 0
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', ↓reduceIte]
            · simp only [edge2Map2, hs0, ↓reduceIte] at hv' ⊢; simp only [hv', Nat.one_ne_zero, ↓reduceIte]
        · simp only [rezkPrism, p2, mkEdge, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map2 j).toFun s)).val = _
            rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
            congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map2 s)
          · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map2 s))
      have h12 : X.map (singleDirMapBetween w i edge2Map0) (φ.toFun (updateDim w i 2) p2) =
          segS0 X.toMultiSSet w i (segD0 X.toMultiSSet w i (φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1))) := by
        have h12_const : X.map (singleDirMapBetween w i edge2Map0) (φ.toFun (updateDim w i 2) p2) =
            φ.toFun (updateDim w i 1) (mkConst 1 ⟨b, by omega⟩ (fun t => if t.val == 1 then d2 else d1)) := by
          rw [← φ.nat]; congr 1; funext j
          by_cases hji : j = i
          · subst hji; simp only [rezkPrism, p2, mkConst, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j edge2Map0 j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_self w j 2), castSimplexMap_left (updateDim_self w j 1)]
              have hv' := singleDirMapBetween_self_val w j edge2Map0 s
              by_cases hs0 : s.val = 0
              · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢; simp only [triMap2, constSimplexMap, hv', Nat.one_ne_zero, ↓reduceIte]
              · simp only [edge2Map0, hs0, ↓reduceIte] at hv' ⊢
                simp only [triMap2, constSimplexMap, hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
            · funext s
              have hv' := singleDirMapBetween_self_val w j edge2Map0 s
              have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
              rcases hsc with h0 | h1
              · simp only [edge2Map0, h0, ↓reduceIte] at hv' ⊢; simp only [hv', Nat.one_ne_zero, ↓reduceIte]; rfl
              · simp only [edge2Map0, h1, Nat.one_ne_zero, ↓reduceIte] at hv' ⊢
                simp only [hv', show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rfl
          · simp only [rezkPrism, p2, mkConst, hji, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i edge2Map0 j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_ne w hji 2), castSimplexMap_left (updateDim_ne w hji 1)]
              congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji edge2Map0 s)
            · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji edge2Map0 s))
        rw [h12_const, hconst_iso ⟨b, by omega⟩ d1 d2 1 (fun t => t.val == 1)]
        have hd0eq : segD0 X.toMultiSSet w i (φ.toFun (updateDim w i 1) (mkEdge a b hab hb c2 d1)) =
            φ.toFun (updateDim w i 0) (mkConst 0 ⟨b, by omega⟩ (fun _ => d1)) := by
          refine (φ.nat (singleDirMapBetween w i face0Map) _).symm.trans (congrArg (φ.toFun (updateDim w i 0)) ?_)
          funext j
          by_cases hji : j = i
          · subst hji; simp only [rezkPrism, mkEdge, mkConst, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w j face0Map j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_self w j 1), castSimplexMap_left (updateDim_self w j 0)]
              have hv' := singleDirMapBetween_self_val w j face0Map s
              simp only [edgeMap1, constSimplexMap]; rw [hv']; simp only [face0Map, Nat.one_ne_zero, ↓reduceIte]
            · funext s
              have hv' := singleDirMapBetween_self_val w j face0Map s
              dsimp only; rw [hv']; simp only [face0Map, Nat.one_ne_zero, ↓reduceIte]
          · simp only [rezkPrism, mkEdge, mkConst, hji, ↓reduceDIte]
            refine Prod.ext ?_ ?_
            · apply simplexMap_ext; intro s
              change ((_ : SimplexMap _ _).toFun ((singleDirMapBetween w i face0Map j).toFun s)).val = _
              rw [castSimplexMap_left (updateDim_ne w hji 1), castSimplexMap_left (updateDim_ne w hji 0)]
              congr 1; congr 1; exact Fin.ext (singleDirMapBetween_ne_val w hji face0Map s)
            · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapBetween_ne_val w hji face0Map s))
        rw [← hd0eq]; rfl
      exact h02.symm.trans (h2.trans ((segComp_congr X w i h01 h12 _ _).trans (segComp_id_right X w i _)))
    exact hstep1.trans hstep2.symm
  -- Split on `w i = 0`, `w i = 1`, `2 ≤ w i`
  by_cases hw0 : w i = 0
  · let a := (p1 i).1.toFun ⟨0, Nat.zero_lt_succ _⟩
    let c1 := (p1 i).2 ⟨0, Nat.zero_lt_succ _⟩
    let c2 := (p2 i).2 ⟨0, Nat.zero_lt_succ _⟩
    have h0 := hconst_iso a c1 c2 0 (fun _ => true)
    have hd0 : degen0Map 0 = SimplexMap.id 0 := by apply simplexMap_ext; intro ⟨t, ht⟩; omega
    rw [hd0, singleDirMapBetween_id] at h0; rw [X.map_id] at h0
    have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (pu1 pu2 : (rezkPrism v q).obj u),
        φ.toFun u pu1 = φ.toFun u pu2 →
        (∀ j s, ((pu1 j).1.toFun s).val = ((p1 j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
        (∀ j s, (pu1 j).2 s = (p1 j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
        (∀ j s, ((pu2 j).1.toFun s).val = ((p2 j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
        (∀ j s, (pu2 j).2 s = (p2 j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
        φ.toFun w p1 = φ.toFun w p2 := by
      intro u hu pu1 pu2 heq h1a h1b h2a h2b; subst hu
      have hp1 : pu1 = p1 := by funext j; exact Prod.ext (simplexMap_ext (h1a j)) (funext (h1b j))
      have hp2 : pu2 = p2 := by funext j; exact Prod.ext (simplexMap_ext (h2a j)) (funext (h2b j))
      rw [← hp1, ← hp2]; exact heq
    apply hcast _ (updateDim_same w i 0 hw0) _ _ h0.symm
    · intro j s
      by_cases hji : j = i
      · subst hji; simp only [mkConst, ↓reduceDIte]
        rw [castSimplexMap_left (updateDim_self w j 0)]
        have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
        simp only [a, constSimplexMap, hs0]
      · simp only [mkConst, hji, ↓reduceDIte]
        exact castSimplexMap_left (updateDim_ne w hji 0) (p1 j).1 s
    · intro j s
      by_cases hji : j = i
      · subst hji; simp only [mkConst, ↓reduceDIte]
        have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
        simp only [c1, hs0]
      · simp only [mkConst, hji, ↓reduceDIte]
    · intro j s
      by_cases hji : j = i
      · subst hji; simp only [mkConst, ↓reduceDIte]
        rw [castSimplexMap_left (updateDim_self w j 0), ← hσ j]
        have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
        simp only [a, constSimplexMap, hs0]
      · simp only [mkConst, hji, ↓reduceDIte]
        rw [castSimplexMap_left (updateDim_ne w hji 0), hσ j]
    · intro j s
      by_cases hji : j = i
      · subst hji; simp only [mkConst, ↓reduceDIte]
        have hs0 : s.val = 0 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
        simp only [c2, ↓reduceIte, hs0]
      · simp only [mkConst, hji, ↓reduceDIte, hβ j hji]
  · by_cases hw1 : w i = 1
    · let a := ((p1 i).1.toFun ⟨0, by omega⟩).val
      let b := ((p1 i).1.toFun ⟨1, by omega⟩).val
      have hab : a ≤ b := (p1 i).1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      have hb : b ≤ v i := Nat.lt_succ_iff.mp ((p1 i).1.toFun ⟨1, by omega⟩).isLt
      have he := hedge_indep a b hab hb
        ((p1 i).2 ⟨0, by omega⟩) ((p1 i).2 ⟨1, by omega⟩)
        ((p2 i).2 ⟨0, by omega⟩) ((p2 i).2 ⟨1, by omega⟩)
      have hcast : ∀ (u : Fin n → Nat) (hu : u = w) (pu1 pu2 : (rezkPrism v q).obj u),
          φ.toFun u pu1 = φ.toFun u pu2 →
          (∀ j s, ((pu1 j).1.toFun s).val = ((p1 j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
          (∀ j s, (pu1 j).2 s = (p1 j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
          (∀ j s, ((pu2 j).1.toFun s).val = ((p2 j).1.toFun ⟨s.val, by rw [← hu]; exact s.isLt⟩).val) →
          (∀ j s, (pu2 j).2 s = (p2 j).2 ⟨s.val, by rw [← hu]; exact s.isLt⟩) →
          φ.toFun w p1 = φ.toFun w p2 := by
        intro u hu pu1 pu2 heq h1a h1b h2a h2b; subst hu
        have hp1 : pu1 = p1 := by funext j; exact Prod.ext (simplexMap_ext (h1a j)) (funext (h1b j))
        have hp2 : pu2 = p2 := by funext j; exact Prod.ext (simplexMap_ext (h2a j)) (funext (h2b j))
        rw [← hp1, ← hp2]; exact heq
      apply hcast _ (updateDim_same w i 1 hw1) _ _ he
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [mkEdge, ↓reduceDIte]
          rw [castSimplexMap_left (updateDim_self w j 1)]
          have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          rcases hsc with h0 | h1
          · simp only [a, b, edgeMap1, h0, ↓reduceIte]
          · simp only [a, b, edgeMap1, h1, Nat.one_ne_zero, ↓reduceIte]
        · simp only [mkEdge, hji, ↓reduceDIte]
          exact castSimplexMap_left (updateDim_ne w hji 1) (p1 j).1 s
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [mkEdge, ↓reduceDIte]
          have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          rcases hsc with h0 | h1
          · simp only [h0, ↓reduceIte]
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
        · simp only [mkEdge, hji, ↓reduceDIte]
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [mkEdge, ↓reduceDIte]
          rw [castSimplexMap_left (updateDim_self w j 1), ← hσ j]
          have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          rcases hsc with h0 | h1
          · simp only [a, b, edgeMap1, h0, ↓reduceIte]
          · simp only [a, b, edgeMap1, h1, Nat.one_ne_zero, ↓reduceIte]
        · simp only [mkEdge, hji, ↓reduceDIte]
          rw [castSimplexMap_left (updateDim_ne w hji 1), hσ j]
      · intro j s
        by_cases hji : j = i
        · subst hji; simp only [mkEdge, ↓reduceDIte]
          have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
          rcases hsc with h0 | h1
          · simp only [h0, ↓reduceIte]
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
        · simp only [mkEdge, hji, ↓reduceDIte, hβ j hji]
    · have hge2 : 2 ≤ w i := by omega
      rw [← X.segal_left_inv w i hge2 (φ.toFun w p1), ← X.segal_left_inv w i hge2 (φ.toFun w p2)]
      congr 1
      apply spineTuple_ext; intro ⟨k, hk⟩
      change X.map (singleDirMapFrom w i (spineMap (w i) ⟨k, hk⟩)) (φ.toFun w p1) =
        X.map (singleDirMapFrom w i (spineMap (w i) ⟨k, hk⟩)) (φ.toFun w p2)
      rw [← φ.nat, ← φ.nat]
      let a := ((p1 i).1.toFun ⟨k, by omega⟩).val
      let b := ((p1 i).1.toFun ⟨k + 1, by omega⟩).val
      have hab : a ≤ b := (p1 i).1.mono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Nat.le_succ k)
      have hb : b ≤ v i := Nat.lt_succ_iff.mp ((p1 i).1.toFun ⟨k + 1, by omega⟩).isLt
      have he := hedge_indep a b hab hb
        ((p1 i).2 ⟨k, by omega⟩) ((p1 i).2 ⟨k + 1, by omega⟩)
        ((p2 i).2 ⟨k, by omega⟩) ((p2 i).2 ⟨k + 1, by omega⟩)
      have hL : (rezkPrism v q).map (singleDirMapFrom w i (spineMap (w i) ⟨k, hk⟩)) p1 =
          mkEdge a b hab hb ((p1 i).2 ⟨k, by omega⟩) ((p1 i).2 ⟨k + 1, by omega⟩) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp only [rezkPrism, mkEdge, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_self w j 1)]
            have h1 := singleDirMapFrom_self_val w j (spineMap (w j) ⟨k, hk⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1'
            · simp only [spineMap, h0, ↓reduceIte] at h1
              simp only [a, b, edgeMap1, h0, ↓reduceIte]; exact congrArg (fun x => ((p1 j).1.toFun x).val) (Fin.ext h1)
            · simp only [spineMap, h1', Nat.one_ne_zero, ↓reduceIte] at h1
              simp only [edgeMap1, h1', Nat.one_ne_zero, ↓reduceIte]; exact congrArg (fun x => ((p1 j).1.toFun x).val) (Fin.ext h1)
          · funext s
            have h1 := singleDirMapFrom_self_val w j (spineMap (w j) ⟨k, hk⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1'
            · simp only [spineMap, h0, ↓reduceIte] at h1
              simp only [h0, ↓reduceIte]; exact congrArg (p1 j).2 (Fin.ext h1)
            · simp only [spineMap, h1', Nat.one_ne_zero, ↓reduceIte] at h1
              simp only [h1', Nat.one_ne_zero, ↓reduceIte]; exact congrArg (p1 j).2 (Fin.ext h1)
        · simp only [rezkPrism, mkEdge, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_ne w hji 1)]
            exact congrArg (fun x => ((p1 j).1.toFun x).val) (Fin.ext (singleDirMapFrom_ne_val w hji (spineMap (w i) ⟨k, hk⟩) s))
          · funext s; exact congrArg (p1 j).2 (Fin.ext (singleDirMapFrom_ne_val w hji (spineMap (w i) ⟨k, hk⟩) s))
      have hR : (rezkPrism v q).map (singleDirMapFrom w i (spineMap (w i) ⟨k, hk⟩)) p2 =
          mkEdge a b hab hb ((p2 i).2 ⟨k, by omega⟩) ((p2 i).2 ⟨k + 1, by omega⟩) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp only [rezkPrism, mkEdge, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_self w j 1), ← hσ j]
            have h1 := singleDirMapFrom_self_val w j (spineMap (w j) ⟨k, hk⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1'
            · simp only [spineMap, h0, ↓reduceIte] at h1
              simp only [a, b, edgeMap1, h0, ↓reduceIte]; exact congrArg (fun x => ((p1 j).1.toFun x).val) (Fin.ext h1)
            · simp only [spineMap, h1', Nat.one_ne_zero, ↓reduceIte] at h1
              simp only [edgeMap1, h1', Nat.one_ne_zero, ↓reduceIte]; exact congrArg (fun x => ((p1 j).1.toFun x).val) (Fin.ext h1)
          · funext s
            have h1 := singleDirMapFrom_self_val w j (spineMap (w j) ⟨k, hk⟩) s
            have hsc : s.val = 0 ∨ s.val = 1 := by have := Nat.lt_of_lt_of_eq s.isLt (congrArg (· + 1) (updateDim_self _ _ _)); omega
            rcases hsc with h0 | h1'
            · simp only [spineMap, h0, ↓reduceIte] at h1
              simp only [h0, ↓reduceIte]; exact congrArg (p2 j).2 (Fin.ext h1)
            · simp only [spineMap, h1', Nat.one_ne_zero, ↓reduceIte] at h1
              simp only [h1', Nat.one_ne_zero, ↓reduceIte]; exact congrArg (p2 j).2 (Fin.ext h1)
        · simp only [rezkPrism, mkEdge, hji, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · apply simplexMap_ext; intro s
            rw [castSimplexMap_left (updateDim_ne w hji 1), ← hσ j]
            exact congrArg (fun x => ((p1 j).1.toFun x).val) (Fin.ext (singleDirMapFrom_ne_val w hji (spineMap (w i) ⟨k, hk⟩) s))
          · funext s; rw [← hβ j hji]; exact congrArg (p1 j).2 (Fin.ext (singleDirMapFrom_ne_val w hji (spineMap (w i) ⟨k, hk⟩) s))
      rw [hL, hR]; exact he

private theorem complete_rezkPhi_indep_all {n : Nat} (X : StrictNFoldSegalSet n)
    (hcomp : ∀ i : Fin n, IsCompleteAtSpace (constSpace X.toMultiSSet) i)
    (v : Fin n → Nat) (q : Nat) (φ : (RezkComp X.toMultiSSet).obj v q)
    (w : Fin n → Nat) (p1 p2 : (rezkPrism v q).obj w)
    (hσ : ∀ j : Fin n, (p1 j).1 = (p2 j).1) :
    φ.toFun w p1 = φ.toFun w p2 := by
  let mix : Nat → (rezkPrism v q).obj w := fun k j =>
    ((p1 j).1, if j.val < k then (p2 j).2 else (p1 j).2)
  have hstep : ∀ k : Nat, k ≤ n → φ.toFun w (mix 0) = φ.toFun w (mix k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      apply complete_rezkPhi_indep_dir X ⟨k, by omega⟩ (hcomp ⟨k, by omega⟩) v q φ w (mix k) (mix (k + 1))
      · intro j; rfl
      · intro j hne
        have hjk : j.val ≠ k := fun h => hne (Fin.ext h)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := by omega
          simp only [mix, hlt, hlt', ↓reduceIte]
        · have hlt' : ¬ j.val < k + 1 := by omega
          simp only [mix, hlt, hlt', ↓reduceIte]
  have h0 : mix 0 = p1 := by
    funext j
    have hnot : ¬ j.val < 0 := Nat.not_lt_zero _
    simp only [mix, hnot, ↓reduceIte]
  have hn : mix n = p2 := by
    funext j
    simp only [mix, j.isLt, ↓reduceIte, hσ j]
  rw [← h0, ← hn]
  exact hstep n (Nat.le_refl n)

private theorem complete_rezkEta_bijective {n : Nat} (X : StrictNFoldSegalSet n)
    (hcomp : ∀ i : Fin n, IsCompleteAtSpace (constSpace X.toMultiSSet) i)
    (v : Fin n → Nat) (q : Nat) :
    ∃ inv : (RezkComp X.toMultiSSet).obj v q → (constSpace X.toMultiSSet).obj v q,
      (∀ x, inv ((rezkEta X.toMultiSSet).toFun v q x) = x) ∧
      (∀ y, (rezkEta X.toMultiSSet).toFun v q (inv y) = y) := by
  let inv : (RezkComp X.toMultiSSet).obj v q → X.obj v := fun φ =>
    φ.toFun v (fun i => (SimplexMap.id (v i), fun _ => ⟨0, Nat.zero_lt_succ q⟩))
  refine ⟨inv, ?_, ?_⟩
  · intro x
    exact X.map_id x
  · intro φ
    apply multiSSetHom_ext; intro w p
    refine (φ.nat (fun i => (p i).1) (fun i => (SimplexMap.id (v i), fun _ => ⟨0, Nat.zero_lt_succ q⟩))).symm.trans ?_
    exact complete_rezkPhi_indep_all X hcomp v q φ w _ p (fun _ => rfl)

private theorem rezkComp_universal_property {n : Nat} (X : MultiSSet n) (Z : StrictNFoldSegalSet n)
    (hZ : ∀ i : Fin n, IsCompleteAtSpace (constSpace Z.toMultiSSet) i) :
    ∃ inv : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet) →
            NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet),
      (∀ g, inv (NFoldSSpaceHom.comp g (rezkEta X)) = g) ∧
      (∀ f, NFoldSSpaceHom.comp (inv f) (rezkEta X) = f) := by
  let inv : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet) →
      NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet) := fun f =>
    { toFun := fun v q φ =>
        f.toFun v 0 (φ.toFun v (fun i => (SimplexMap.id (v i), fun _ => ⟨0, Nat.zero_lt_succ q⟩)))
      nat := fun {v w q' q} m θ φ => by
        let f0φ : (RezkComp Z.toMultiSSet).obj v q :=
          { toFun := fun u p => f.toFun u 0 (φ.toFun u p)
            nat := fun {u u'} h p => by
              rw [φ.nat h p]
              exact f.nat h (SimplexMap.id 0) (φ.toFun u p) }
        have h1 : f.toFun w 0 (((RezkComp X).map m θ φ).toFun w
            (fun i => (SimplexMap.id (w i), fun _ => ⟨0, Nat.zero_lt_succ q'⟩))) =
            f0φ.toFun w (fun i => (m i, fun _ => θ.toFun ⟨0, Nat.zero_lt_succ q'⟩)) := rfl
        have h2 : Z.map m (f.toFun v 0 (φ.toFun v (fun i => (SimplexMap.id (v i), fun _ => ⟨0, Nat.zero_lt_succ q⟩)))) =
            f0φ.toFun w (fun i => (m i, fun _ => ⟨0, Nat.zero_lt_succ q⟩)) :=
          (f.nat m (SimplexMap.id 0) _).symm.trans (congrArg (f.toFun w 0) (φ.nat m _).symm)
        change f.toFun w 0 (((RezkComp X).map m θ φ).toFun w _) = Z.map m _
        rw [h1, h2]
        exact complete_rezkPhi_indep_all Z hZ v q f0φ w _ _ (fun _ => rfl) }
  refine ⟨inv, ?_, ?_⟩
  · intro g
    apply nFoldSSpaceHom_ext; intro v q φ
    let θ0 : SimplexMap 0 q := constSimplexMap 0 q ⟨0, Nat.zero_lt_succ q⟩
    have hgnat := g.nat (fun i => SimplexMap.id (v i)) θ0 φ
    have hgnat' : g.toFun v 0 ((RezkComp X).map (fun i => SimplexMap.id (v i)) θ0 φ) = g.toFun v q φ :=
      hgnat.trans (Z.toMultiSSet.map_id (g.toFun v q φ))
    rw [← hgnat']
    change g.toFun v 0 ((rezkEta X).toFun v 0 (φ.toFun v (fun i => (SimplexMap.id (v i), fun _ => ⟨0, Nat.zero_lt_succ q⟩)))) =
      g.toFun v 0 ((RezkComp X).map (fun i => SimplexMap.id (v i)) θ0 φ)
    congr 1
    apply multiSSetHom_ext; intro w p
    exact (φ.nat (fun i => (p i).1) (fun i => (SimplexMap.id (v i), fun _ => ⟨0, Nat.zero_lt_succ q⟩))).symm
  · intro f
    apply nFoldSSpaceHom_ext; intro v q x
    have hfnat := f.nat (fun i => SimplexMap.id (v i)) (degen0Map q) x
    have h1 : f.toFun v q x = f.toFun v 0 x := by
      have hx : (constSpace X).map (fun i => SimplexMap.id (v i)) (degen0Map q) x = x := X.map_id x
      have hz : (constSpace Z.toMultiSSet).map (fun i => SimplexMap.id (v i)) (degen0Map q) (f.toFun v 0 x) = f.toFun v 0 x :=
        Z.toMultiSSet.map_id (f.toFun v 0 x)
      rw [hx, hz] at hfnat
      exact hfnat
    exact (congrArg (f.toFun v 0) (X.map_id x)).trans h1.symm

/-! ### 7. Part 4: Completion Is Strictly NOT a Reedy / Levelwise Fibrant Replacement -/

private theorem rezkComp_not_reedy_fibrant_replacement (n : Nat) (i₀ : Fin n) :
    let E := walkingIsoInDir n i₀
    let v0 : Fin n → Nat := fun _ => 0
    (¬ ∀ y : (RezkComp E).obj v0 1,
        ∃ x : (constSpace E).obj v0 1, (rezkEta E).toFun v0 1 x = y) ∧
    ¬ IsSimpliciallyContractible (spaceAt (constSpace E) v0) ∧
    IsSimpliciallyContractible (spaceAt (RezkComp E) v0) := by
  intro E v0
  refine ⟨?_, ?_, ?_⟩
  · intro hsurj
    let y : (RezkComp E).obj v0 1 :=
      { toFun := fun _ p t => ((p i₀).2 t).val == 1
        nat := fun _ _ => rfl }
    rcases hsurj y with ⟨x, hx⟩
    let w1 : Fin n → Nat := fun _ => 1
    let p1 : (rezkPrism v0 1).obj w1 := fun _ => (degen0Map 1, fun t => t)
    have hp := congrArg (fun (ψ : (RezkComp E).obj v0 1) => ψ.toFun w1 p1) hx
    have h0 := congrArg (fun fn => fn ⟨0, Nat.zero_lt_succ 1⟩) hp
    have h1 := congrArg (fun fn => fn ⟨1, Nat.lt_succ_self 1⟩) hp
    exact Bool.false_ne_true (h0.symm.trans h1)
  · intro hcontr
    rcases hcontr with ⟨g, ⟨H⟩, _⟩
    let A := spaceAt (constSpace E) v0
    have hA : ∀ {q' q : Nat} (θ : SimplexMap q' q) (x : A.obj q),
        A.map θ x = A.map (degen0Map q') (A.map (constSimplexMap 0 q ⟨0, Nat.zero_lt_succ q⟩) x) := by
      intro q' q θ x; rfl
    have heqF := homotopy_eq_of_const_target hA H (fun _ => false)
    have heqT := homotopy_eq_of_const_target hA H (fun _ => true)
    have h0 : false = true :=
      congrArg (fun fn => fn ⟨0, Nat.zero_lt_one⟩) (heqF.symm.trans heqT)
    exact Bool.false_ne_true h0
  · let A := spaceAt (RezkComp E) v0
    let f : SSetHom A pointSSet := { toFun := fun _ _ => (), nat := fun _ _ => rfl }
    let g : SSetHom pointSSet A :=
      { toFun := fun _ _ => { toFun := fun _ _ _ => false, nat := fun _ _ => rfl }
        nat := fun _ _ => rfl }
    refine ⟨g, ?_, ?_⟩
    · refine ⟨{
        homotopy := fun _ ε φ =>
          { toFun := fun w p t => (φ.toFun w p t) && ((ε.toFun ((p i₀).2 t)).val == 1)
            nat := fun h p => by
              funext t
              exact congrArg (fun b => b && ((ε.toFun ((p i₀).2 ((h i₀).toFun t))).val == 1))
                (congrFun (φ.nat h p) t) }
        nat := fun _ _ _ => rfl
        at0 := fun _ _ => by
          apply multiSSetHom_ext; intro w p; funext t
          simp only [constDelta1, Bool.false_eq_true, ↓reduceIte]
          exact Bool.and_false _
        at1 := fun _ _ => by
          apply multiSSetHom_ext; intro w p; funext t
          simp only [constDelta1, ↓reduceIte, beq_self_eq_true, Bool.and_true]
          rfl }⟩
    · have hfg : SSetHom.comp f g = SSetHom.id pointSSet := by
        apply sSetHom_ext; intro _ u; cases u; rfl
      rw [hfg]
      exact ⟨constHomotopy (SSetHom.id pointSSet)⟩

/-! ### 8. Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_80614.main :=
  ⟨⟨fun _ X i => rezkComp_isCompleteAt X i,
    fun _ X => ⟨rezkComp_isStrictNFoldSegalSpace X, fun i => rezkComp_isCompleteAt X.toMultiSSet i⟩⟩,
   fun n i₀ => ⟨walkingIsoInDir_segal n i₀,
     fun j hji => walkingIsoInDir_complete_other n i₀ j hji,
     walkingIsoInDir_not_complete_self n i₀⟩,
   ⟨fun _ X hcomp v q => complete_rezkEta_bijective X hcomp v q,
    fun _ X Z hZ => rezkComp_universal_property X Z hZ⟩,
   fun n i₀ => rezkComp_not_reedy_fibrant_replacement n i₀⟩
