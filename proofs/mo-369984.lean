import OMAStatements.S_mo_369984

namespace OMA_mo_369984

open OMA.S_mo_369984

/-! ### Part 1A: `SegalRealSpace` → `AntiInvMonoid` -/

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

private theorem spineMap_rev (n : Nat) (k : Fin n) :
    (spineMap n k).rev = spineMap n ⟨n - 1 - k.val, by omega⟩ := by
  apply simplexMap_ext; intro i
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
    apply Fin.ext
    simp [SimplexMap.rev, revFin, spineMap]
    omega
  | succ i' =>
    have hi' : i' = 0 := by omega
    subst hi'
    apply Fin.ext
    simp [SimplexMap.rev, revFin, spineMap]
    omega

private theorem degen0Map_rev : degen0Map.rev = degen0Map := by
  apply simplexMap_ext; intro i; apply Fin.ext
  simp only [SimplexMap.rev, revFin, degen0Map]

private theorem compFaceMap_rev : compFaceMap.rev = compFaceMap := by
  apply simplexMap_ext; intro i
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
    apply Fin.ext
    simp only [SimplexMap.rev, revFin, compFaceMap]
    rfl
  | succ i' =>
    have hi' : i' = 0 := by omega
    subst hi'
    apply Fin.ext
    simp only [SimplexMap.rev, revFin, compFaceMap]
    rfl

private def mkSimplex1 (n : Nat) (a b : Nat) (ha : a ≤ b) (hb : b ≤ n) : SimplexMap 1 n where
  toFun i := if i.val = 0 then ⟨a, by omega⟩ else ⟨b, by omega⟩
  mono i j hij := by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

private def face2of3 (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 3) : SimplexMap 2 3 where
  toFun i := if i.val = 0 then ⟨a, by omega⟩ else if i.val = 1 then ⟨b, by omega⟩ else ⟨c, by omega⟩
  mono i j hij := by
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
    simp [hi0, hi1, hj0, hj1] <;> omega

private def s0Map : SimplexMap 2 1 where
  toFun i := if i.val = 0 then ⟨0, by omega⟩ else if i.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono i j hij := by
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
    simp [hi0, hi1, hj0, hj1] <;> omega

private def s1Map : SimplexMap 2 1 where
  toFun i := if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono i j hij := by
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
    simp only [hi0, hj0, ↓reduceIte] <;> omega

private def pt0Map : SimplexMap 0 1 where
  toFun _ := ⟨0, by omega⟩
  mono _ _ _ := Nat.le_refl 0

private def pt1Map : SimplexMap 0 1 where
  toFun _ := ⟨1, by omega⟩
  mono _ _ _ := Nat.le_refl 1

private theorem segalMap_tau (X : SegalRealSpace) (n : Nat) (x : X.sSet.obj n) :
    segalMap X.sSet n (X.sSet.tau x) = segalTargetTau X.sSet n (segalMap X.sSet n x) := by
  funext k
  simp only [segalMap, segalTargetTau]
  rw [X.sSet.map_tau, spineMap_rev]

private theorem segalMul_assoc (X : SegalRealSpace) (a b c : X.sSet.obj 1) :
    segalMul X (segalMul X a b) c = segalMul X a (segalMul X b c) := by
  let v3 : Fin 3 → X.sSet.obj 1 := fun k => if k.val = 0 then a else if k.val = 1 then b else c
  let x3 : X.sSet.obj 3 := X.segalInv 3 v3
  have hx3 : ∀ k : Fin 3, X.sSet.map (spineMap 3 k) x3 = v3 k :=
    fun k => congrFun (X.segal_right_inv 3 v3) k
  let d0 : SimplexMap 2 3 := face2of3 1 2 3 (by omega) (by omega) (by omega)
  let d1 : SimplexMap 2 3 := face2of3 0 2 3 (by omega) (by omega) (by omega)
  let d2 : SimplexMap 2 3 := face2of3 0 1 3 (by omega) (by omega) (by omega)
  let d3 : SimplexMap 2 3 := face2of3 0 1 2 (by omega) (by omega) (by omega)
  have hd3_eq : X.sSet.map d3 x3 = X.segalInv 2 (fun k => if k.val = 0 then a else b) := by
    rw [← X.segal_left_inv 2 (X.sSet.map d3 x3)]
    congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d3 (spineMap 2 ⟨0, by omega⟩) = spineMap 3 ⟨0, by omega⟩ := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, hx3 ⟨0, by omega⟩]; rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d3 (spineMap 2 ⟨1, by omega⟩) = spineMap 3 ⟨1, by omega⟩ := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, hx3 ⟨1, by omega⟩]; rfl
  have hd0_eq : X.sSet.map d0 x3 = X.segalInv 2 (fun k => if k.val = 0 then b else c) := by
    rw [← X.segal_left_inv 2 (X.sSet.map d0 x3)]
    congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d0 (spineMap 2 ⟨0, by omega⟩) = spineMap 3 ⟨1, by omega⟩ := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, hx3 ⟨1, by omega⟩]; rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d0 (spineMap 2 ⟨1, by omega⟩) = spineMap 3 ⟨2, by omega⟩ := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, hx3 ⟨2, by omega⟩]; rfl
  have hd1_eq : X.sSet.map d1 x3 = X.segalInv 2 (fun k => if k.val = 0 then segalMul X a b else c) := by
    rw [← X.segal_left_inv 2 (X.sSet.map d1 x3)]
    congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d1 (spineMap 2 ⟨0, by omega⟩) = SimplexMap.comp d3 compFaceMap := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, X.sSet.map_comp, hd3_eq]; rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d1 (spineMap 2 ⟨1, by omega⟩) = spineMap 3 ⟨2, by omega⟩ := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, hx3 ⟨2, by omega⟩]; rfl
  have hd2_eq : X.sSet.map d2 x3 = X.segalInv 2 (fun k => if k.val = 0 then a else segalMul X b c) := by
    rw [← X.segal_left_inv 2 (X.sSet.map d2 x3)]
    congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d2 (spineMap 2 ⟨0, by omega⟩) = spineMap 3 ⟨0, by omega⟩ := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, hx3 ⟨0, by omega⟩]; rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp d2 (spineMap 2 ⟨1, by omega⟩) = SimplexMap.comp d0 compFaceMap := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, X.sSet.map_comp, hd0_eq]; rfl
  change X.sSet.map compFaceMap (X.segalInv 2 (fun k => if k.val = 0 then segalMul X a b else c)) =
    X.sSet.map compFaceMap (X.segalInv 2 (fun k => if k.val = 0 then a else segalMul X b c))
  rw [← hd1_eq, ← hd2_eq, ← X.sSet.map_comp, ← X.sSet.map_comp]
  congr 1
  apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl

private theorem one_segalMul (X : SegalRealSpace) (a : X.sSet.obj 1) :
    segalMul X (segalUnit X) a = a := by
  have hs0 : X.sSet.map s0Map a = X.segalInv 2 (fun k => if k.val = 0 then segalUnit X else a) := by
    rw [← X.segal_left_inv 2 (X.sSet.map s0Map a)]
    congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp s0Map (spineMap 2 ⟨0, by omega⟩) = SimplexMap.comp pt0Map degen0Map := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, X.sSet.map_comp, X.pt0_uniq (X.sSet.map pt0Map a)]; rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp s0Map (spineMap 2 ⟨1, by omega⟩) = SimplexMap.id 1 := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv with
        | zero => rfl
        | succ i' => have hi0 : i' = 0 := (by omega); subst hi0; rfl
      rw [h, X.sSet.map_id]; rfl
  simp only [segalMul]
  rw [← hs0, ← X.sSet.map_comp]
  have h : SimplexMap.comp s0Map compFaceMap = SimplexMap.id 1 := by
    apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv with
    | zero => rfl
    | succ i' => have hi0 : i' = 0 := (by omega); subst hi0; rfl
  rw [h, X.sSet.map_id]

private theorem segalMul_one (X : SegalRealSpace) (a : X.sSet.obj 1) :
    segalMul X a (segalUnit X) = a := by
  have hs1 : X.sSet.map s1Map a = X.segalInv 2 (fun k => if k.val = 0 then a else segalUnit X) := by
    rw [← X.segal_left_inv 2 (X.sSet.map s1Map a)]
    congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp s1Map (spineMap 2 ⟨0, by omega⟩) = SimplexMap.id 1 := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv with
        | zero => rfl
        | succ i' => have hi0 : i' = 0 := (by omega); subst hi0; rfl
      rw [h, X.sSet.map_id]; rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'
      simp only [segalMap, ← X.sSet.map_comp]
      have h : SimplexMap.comp s1Map (spineMap 2 ⟨1, by omega⟩) = SimplexMap.comp pt1Map degen0Map := by
        apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv <;> rfl
      rw [h, X.sSet.map_comp, X.pt0_uniq (X.sSet.map pt1Map a)]; rfl
  simp only [segalMul]
  rw [← hs1, ← X.sSet.map_comp]
  have h : SimplexMap.comp s1Map compFaceMap = SimplexMap.id 1 := by
    apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩; cases iv with
    | zero => rfl
    | succ i' => have hi0 : i' = 0 := (by omega); subst hi0; rfl
  rw [h, X.sSet.map_id]

private theorem tau_segalUnit' (X : SegalRealSpace) :
    X.sSet.tau (segalUnit X) = segalUnit X := by
  simp only [segalUnit]
  have h := X.sSet.map_tau degen0Map X.pt0
  rw [degen0Map_rev, X.pt0_uniq (X.sSet.tau X.pt0)] at h
  exact h.symm

private theorem tau_segalMul (X : SegalRealSpace) (a b : X.sSet.obj 1) :
    X.sSet.tau (segalMul X a b) = segalMul X (X.sSet.tau b) (X.sSet.tau a) := by
  let x := X.segalInv 2 (fun k => if k.val = 0 then a else b)
  have htx : X.sSet.tau x = X.segalInv 2 (fun k => if k.val = 0 then X.sSet.tau b else X.sSet.tau a) := by
    rw [← X.segal_left_inv 2 (X.sSet.tau x)]
    congr 1; rw [segalMap_tau]
    funext k
    simp only [segalTargetTau, x, X.segal_right_inv]
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => rfl
    | succ k' =>
      have hk' : k' = 0 := by omega
      subst hk'; rfl
  simp only [segalMul]
  have h := X.sSet.map_tau compFaceMap x
  rw [compFaceMap_rev] at h
  rw [← h, htx]

private theorem part1A (X : SegalRealSpace) :
    (∀ (n : Nat) (x : X.sSet.obj n),
      segalMap X.sSet n (X.sSet.tau x) = segalTargetTau X.sSet n (segalMap X.sSet n x)) ∧
    (∀ a b c, segalMul X (segalMul X a b) c = segalMul X a (segalMul X b c)) ∧
    (∀ a, segalMul X (segalUnit X) a = a) ∧
    (∀ a, segalMul X a (segalUnit X) = a) ∧
    (X.sSet.tau (segalUnit X) = segalUnit X) ∧
    (∀ a b, X.sSet.tau (segalMul X a b) = segalMul X (X.sSet.tau b) (X.sSet.tau a)) :=
  ⟨segalMap_tau X, segalMul_assoc X, one_segalMul X, segalMul_one X, tau_segalUnit' X, tau_segalMul X⟩

/-! ### Part 1B: Real Nerve Realization & Uniqueness up to `RealSSetIso` -/

/-- Product of `v i * v (i+1) * ... * v (i + len - 1)`. -/
private def prodLen (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier) :
    (i len : Nat) → i + len ≤ n → M.Carrier
  | _, 0, _ => M.one
  | i, len + 1, h => M.mul (v ⟨i, by omega⟩) (prodLen M v (i + 1) len (by omega))

private theorem prodLen_congr (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    {i₁ i₂ len₁ len₂ : Nat} (hi : i₁ = i₂) (hlen : len₁ = len₂)
    (h₁ : i₁ + len₁ ≤ n) (h₂ : i₂ + len₂ ≤ n) :
    prodLen M v i₁ len₁ h₁ = prodLen M v i₂ len₂ h₂ := by
  subst hi; subst hlen; rfl

private theorem prodLen_add (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    (i len₁ len₂ : Nat) (h : i + (len₁ + len₂) ≤ n) :
    prodLen M v i (len₁ + len₂) h =
      M.mul (prodLen M v i len₁ (by omega)) (prodLen M v (i + len₁) len₂ (by omega)) := by
  induction len₁ generalizing i with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, prodLen, M.one_mul]
  | succ k ih =>
    have heq : prodLen M v i (k + 1 + len₂) h =
        M.mul (v ⟨i, by omega⟩) (prodLen M v (i + 1) (k + len₂) (by omega)) :=
      prodLen_congr M v rfl (Nat.succ_add k len₂) h (by omega)
    rw [heq, ih (i + 1) (by omega), ← M.mul_assoc]
    congr 1; exact prodLen_congr M v (by omega) rfl _ _

private theorem prodLen_one (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    (i : Nat) (h : i + 1 ≤ n) :
    prodLen M v i 1 h = v ⟨i, by omega⟩ := by
  simp only [prodLen, M.mul_one]

private theorem prodLen_rev (M : AntiInvMonoid) {n : Nat} (v : Fin n → M.Carrier)
    (i len : Nat) (h : i + len ≤ n) :
    M.tau (prodLen M v i len h) =
      prodLen M (fun k : Fin n => M.tau (v ⟨n - 1 - k.val, by omega⟩)) (n - (i + len)) len (by omega) := by
  induction len generalizing i with
  | zero => exact M.tau_one
  | succ k ih =>
    have hstep : prodLen M (fun j : Fin n => M.tau (v ⟨n - 1 - j.val, by omega⟩)) (n - (i + (k + 1))) (k + 1) (by omega) =
        M.mul (prodLen M (fun j : Fin n => M.tau (v ⟨n - 1 - j.val, by omega⟩)) (n - (i + (k + 1))) k (by omega))
          (prodLen M (fun j : Fin n => M.tau (v ⟨n - 1 - j.val, by omega⟩)) (n - (i + (k + 1)) + k) 1 (by omega)) :=
      prodLen_add M (fun j : Fin n => M.tau (v ⟨n - 1 - j.val, by omega⟩)) (n - (i + (k + 1))) k 1 (by omega)
    rw [hstep, prodLen_one]
    simp only [prodLen, M.tau_mul]
    rw [ih (i + 1) (by omega)]
    congr 1
    · exact prodLen_congr M _ (by omega) rfl _ _
    · congr 1; congr 1; exact Fin.ext (by dsimp only; omega)

private def realNerveSSet (M : AntiInvMonoid) : RealSSet where
  obj n := Fin n → M.Carrier
  map {m n} f v k :=
    prodLen M v (f.toFun ⟨k.val, by omega⟩).val
      ((f.toFun ⟨k.val + 1, by omega⟩).val - (f.toFun ⟨k.val, by omega⟩).val)
      (by
        have h1 := f.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ _)
        have h2 := (f.toFun ⟨k.val + 1, by omega⟩).isLt
        omega)
  map_id {n} v := by
    funext k
    simp only [SimplexMap.id]
    exact (prodLen_congr M v rfl (by omega) _ (by omega)).trans (prodLen_one M v k.val (by omega))
  map_comp {k m n} f g v := by
    funext j
    simp only [SimplexMap.comp]
    let a := (f.toFun ⟨j.val, by omega⟩).val
    let b := (f.toFun ⟨j.val + 1, by omega⟩).val
    have hab : a ≤ b := f.mono ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (Nat.le_succ _)
    have hb : b ≤ m := Nat.le_of_lt_succ (f.toFun ⟨j.val + 1, by omega⟩).isLt
    have hlen : ∀ (len : Nat) (h : a + len ≤ m),
        prodLen M (fun r : Fin m =>
          prodLen M v (g.toFun ⟨r.val, by omega⟩).val
            ((g.toFun ⟨r.val + 1, by omega⟩).val - (g.toFun ⟨r.val, by omega⟩).val)
            (by
              have := g.mono ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (Nat.le_succ _)
              have := (g.toFun ⟨r.val + 1, by omega⟩).isLt
              omega)) a len h =
        prodLen M v (g.toFun ⟨a, by omega⟩).val
          ((g.toFun ⟨a + len, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val)
          (by
            have := g.mono ⟨a, by omega⟩ ⟨a + len, by omega⟩ (Nat.le_add_right a len)
            have := (g.toFun ⟨a + len, by omega⟩).isLt
            omega) := by
      intro len
      induction len with
      | zero =>
        intro h
        simp only [Nat.add_zero, Nat.sub_self, prodLen]
      | succ l ih =>
        intro h
        have hstep := prodLen_add M (fun r : Fin m =>
          prodLen M v (g.toFun ⟨r.val, by omega⟩).val
            ((g.toFun ⟨r.val + 1, by omega⟩).val - (g.toFun ⟨r.val, by omega⟩).val)
            (by
              have := g.mono ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (Nat.le_succ _)
              have := (g.toFun ⟨r.val + 1, by omega⟩).isLt
              omega)) a l 1 (by omega)
        rw [hstep, ih (by omega), prodLen_one]
        have hm1 : (g.toFun ⟨a, by omega⟩).val ≤ (g.toFun ⟨a + l, by omega⟩).val :=
          g.mono ⟨a, by omega⟩ ⟨a + l, by omega⟩ (Nat.le_add_right a l)
        have hm2 : (g.toFun ⟨a + l, by omega⟩).val ≤ (g.toFun ⟨a + l + 1, by omega⟩).val :=
          g.mono ⟨a + l, by omega⟩ ⟨a + l + 1, by omega⟩ (Nat.le_succ _)
        have hfin : (⟨a + (l + 1), by omega⟩ : Fin (m + 1)) = ⟨a + l + 1, by omega⟩ :=
          Fin.ext (Nat.add_assoc a l 1).symm
        have hsum : ((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val) +
            ((g.toFun ⟨a + l + 1, by omega⟩).val - (g.toFun ⟨a + l, by omega⟩).val) =
            (g.toFun ⟨a + (l + 1), by omega⟩).val - (g.toFun ⟨a, by omega⟩).val := by rw [hfin]; omega
        have hadd := prodLen_add M v (g.toFun ⟨a, by omega⟩).val
          ((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val)
          ((g.toFun ⟨a + l + 1, by omega⟩).val - (g.toFun ⟨a + l, by omega⟩).val)
          (by have := (g.toFun ⟨a + l + 1, by omega⟩).isLt; omega)
        have hmid : (g.toFun ⟨a, by omega⟩).val + ((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val) =
            (g.toFun ⟨a + l, by omega⟩).val := by omega
        calc M.mul (prodLen M v (g.toFun ⟨a, by omega⟩).val
              ((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val) _)
              (prodLen M v (g.toFun ⟨a + l, by omega⟩).val
                ((g.toFun ⟨a + l + 1, by omega⟩).val - (g.toFun ⟨a + l, by omega⟩).val) _)
            = M.mul (prodLen M v (g.toFun ⟨a, by omega⟩).val
              ((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val) _)
              (prodLen M v ((g.toFun ⟨a, by omega⟩).val + ((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val))
                ((g.toFun ⟨a + l + 1, by omega⟩).val - (g.toFun ⟨a + l, by omega⟩).val) _) := by
                congr 1; exact prodLen_congr M v hmid.symm rfl _ _
          _ = prodLen M v (g.toFun ⟨a, by omega⟩).val
              (((g.toFun ⟨a + l, by omega⟩).val - (g.toFun ⟨a, by omega⟩).val) +
               ((g.toFun ⟨a + l + 1, by omega⟩).val - (g.toFun ⟨a + l, by omega⟩).val)) _ := hadd.symm
          _ = prodLen M v (g.toFun ⟨a, by omega⟩).val
              ((g.toFun ⟨a + (l + 1), by omega⟩).val - (g.toFun ⟨a, by omega⟩).val) _ :=
              prodLen_congr M v rfl hsum _ _
    have hres := hlen (b - a) (by omega)
    have hfa : (⟨a, by omega⟩ : Fin (m + 1)) = f.toFun ⟨j.val, by omega⟩ := Fin.ext rfl
    have hfb : (⟨a + (b - a), by omega⟩ : Fin (m + 1)) = f.toFun ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only [a, b]; omega)
    rw [hres]
    exact prodLen_congr M v (by rw [hfa]) (by rw [hfa, hfb]) _ _
  tau {n} v k := M.tau (v ⟨n - 1 - k.val, by omega⟩)
  tau_invol {n} v := by
    funext k
    simp only [M.tau_invol]
    congr 1; apply Fin.ext; dsimp only; omega
  map_tau {m n} f v := by
    funext k
    dsimp only
    rw [prodLen_rev]
    simp only [SimplexMap.rev, revFin]
    have ha : (⟨m - (m - 1 - k.val + 1), by omega⟩ : Fin (m + 1)) = ⟨k.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hb : (⟨m - (m - 1 - k.val), by omega⟩ : Fin (m + 1)) = ⟨k.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hm : (f.toFun ⟨k.val, by omega⟩).val ≤ (f.toFun ⟨k.val + 1, by omega⟩).val :=
      f.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ _)
    have hlt' : (f.toFun ⟨k.val + 1, by omega⟩).val ≤ n :=
      Nat.le_of_lt_succ (f.toFun ⟨k.val + 1, by omega⟩).isLt
    have hstart : (f.toFun ⟨k.val, by omega⟩).val =
        n - (n - (f.toFun ⟨m - (m - 1 - k.val), by omega⟩).val +
          (n - (f.toFun ⟨m - (m - 1 - k.val + 1), by omega⟩).val -
            (n - (f.toFun ⟨m - (m - 1 - k.val), by omega⟩).val))) := by
      rw [ha, hb]; omega
    have hlen' : (f.toFun ⟨k.val + 1, by omega⟩).val - (f.toFun ⟨k.val, by omega⟩).val =
        n - (f.toFun ⟨m - (m - 1 - k.val + 1), by omega⟩).val -
          (n - (f.toFun ⟨m - (m - 1 - k.val), by omega⟩).val) := by
      rw [ha, hb]; omega
    exact prodLen_congr M (fun j : Fin n => M.tau (v ⟨n - 1 - j.val, by omega⟩)) hstart hlen' _ _

private def realNerve (M : AntiInvMonoid) : SegalRealSpace where
  sSet := realNerveSSet M
  pt0 := Fin.elim0
  pt0_uniq x := funext (fun i => Fin.elim0 i)
  segalInv n v k := v k ⟨0, Nat.zero_lt_one⟩
  segal_left_inv n v := by
    funext k
    simp only [segalMap, realNerveSSet, spineMap, ↓reduceIte]
    have h1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val - (⟨k.val, by omega⟩ : Fin (n + 1)).val = 1 := by dsimp only; omega
    exact (prodLen_congr M v rfl h1 _ k.isLt).trans (prodLen_one M v k.val k.isLt)
  segal_right_inv n v := by
    funext k i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi
    simp only [segalMap, realNerveSSet, spineMap, ↓reduceIte]
    have h1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val - (⟨k.val, by omega⟩ : Fin (n + 1)).val = 1 := by dsimp only; omega
    exact (prodLen_congr M (fun j => v j ⟨0, Nat.zero_lt_one⟩) rfl h1 _ k.isLt).trans
      (prodLen_one M (fun j => v j ⟨0, Nat.zero_lt_one⟩) k.val k.isLt)

private def extractedMonoid (X : SegalRealSpace) : AntiInvMonoid where
  Carrier := X.sSet.obj 1
  mul := segalMul X
  one := segalUnit X
  mul_assoc := segalMul_assoc X
  one_mul := one_segalMul X
  mul_one := segalMul_one X
  tau := X.sSet.tau
  tau_invol := X.sSet.tau_invol
  tau_one := tau_segalUnit' X
  tau_mul := tau_segalMul X

private theorem segal_map_mkSimplex1 (X : SegalRealSpace) {n : Nat} (x : X.sSet.obj n)
    (i len : Nat) (h : i + len ≤ n) :
    X.sSet.map (mkSimplex1 n i (i + len) (by omega) (by omega)) x =
      prodLen (extractedMonoid X) (segalMap X.sSet n x) i len h := by
  induction len with
  | zero =>
    simp only [Nat.add_zero, prodLen, extractedMonoid, segalUnit]
    let pt : SimplexMap 0 n := { toFun := fun _ => ⟨i, by omega⟩, mono := fun _ _ _ => Nat.le_refl _ }
    have hcomp : mkSimplex1 n i i (by omega) (by omega) = SimplexMap.comp pt degen0Map := by
      apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv <;> rfl
    rw [hcomp, X.sSet.map_comp, X.pt0_uniq (X.sSet.map pt x)]
  | succ l ih =>
    have hstep := prodLen_add (extractedMonoid X) (segalMap X.sSet n x) i l 1 (by omega)
    rw [hstep, prodLen_one (extractedMonoid X) (segalMap X.sSet n x)]
    let f2 : SimplexMap 2 n := {
      toFun := fun j => if j.val = 0 then ⟨i, by omega⟩ else if j.val = 1 then ⟨i + l, by omega⟩ else ⟨i + l + 1, by omega⟩
      mono := fun a b hab => by
        by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
        by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1 <;>
        simp [ha0, ha1, hb0, hb1] <;> omega
    }
    have hf2 : X.sSet.map f2 x = X.segalInv 2 (fun k =>
        if k.val = 0 then prodLen (extractedMonoid X) (segalMap X.sSet n x) i l (by omega)
        else segalMap X.sSet n x ⟨i + l, by omega⟩) := by
      rw [← X.segal_left_inv 2 (X.sSet.map f2 x)]
      congr 1; funext k
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        simp only [segalMap, ← X.sSet.map_comp]
        have h1 : SimplexMap.comp f2 (spineMap 2 ⟨0, by omega⟩) = mkSimplex1 n i (i + l) (by omega) (by omega) := by
          apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv <;> rfl
        rw [h1, ih (by omega)]; rfl
      | succ k' =>
        have hk' : k' = 0 := by omega
        subst hk'
        simp only [segalMap, ← X.sSet.map_comp]
        have h1 : SimplexMap.comp f2 (spineMap 2 ⟨1, by omega⟩) = spineMap n ⟨i + l, by omega⟩ := by
          apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv <;> rfl
        rw [h1]; rfl
    have hcomp : mkSimplex1 n i (i + (l + 1)) (by omega) (by omega) = SimplexMap.comp f2 compFaceMap := by
      apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv <;> rfl
    rw [hcomp, X.sSet.map_comp, hf2]
    rfl

private theorem prodLen_map {M N : AntiInvMonoid} (φ : M.Carrier → N.Carrier)
    (h1 : φ M.one = N.one) (hm : ∀ a b, φ (M.mul a b) = N.mul (φ a) (φ b))
    {n : Nat} (v : Fin n → M.Carrier) (i len : Nat) (h : i + len ≤ n) :
    φ (prodLen M v i len h) = prodLen N (fun k => φ (v k)) i len h := by
  induction len generalizing i with
  | zero => exact h1
  | succ l ih =>
    simp only [prodLen, hm, ih (i + 1) (by omega)]

private theorem part1B (M : AntiInvMonoid) :
    ∃ X : SegalRealSpace,
      (∃ (toF : M.Carrier → X.sSet.obj 1) (invF : X.sSet.obj 1 → M.Carrier),
        (∀ a, invF (toF a) = a) ∧
        (∀ b, toF (invF b) = b) ∧
        toF M.one = segalUnit X ∧
        (∀ a b, toF (M.mul a b) = segalMul X (toF a) (toF b)) ∧
        (∀ a, toF (M.tau a) = X.sSet.tau (toF a))) ∧
      (∀ Y : SegalRealSpace,
        (∃ (toG : X.sSet.obj 1 → Y.sSet.obj 1) (invG : Y.sSet.obj 1 → X.sSet.obj 1),
          (∀ a, invG (toG a) = a) ∧
          (∀ b, toG (invG b) = b) ∧
          toG (segalUnit X) = segalUnit Y ∧
          (∀ a b, toG (segalMul X a b) = segalMul Y (toG a) (toG b)) ∧
          (∀ a, toG (X.sSet.tau a) = Y.sSet.tau (toG a))) →
        Nonempty (RealSSetIso X.sSet Y.sSet)) := by
  refine ⟨realNerve M, ?_, ?_⟩
  · refine ⟨fun a _ => a, fun v => v ⟨0, Nat.zero_lt_one⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro v; funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]
    · funext k; rfl
    · intro a b; funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      subst hk
      change M.mul a b = M.mul a (M.mul b M.one)
      rw [M.mul_one]
    · intro a; funext k; rfl
  · rintro Y ⟨toG, invG, hli, hri, h1, hm, htau⟩
    refine ⟨{
      toFun := fun {n} x => Y.segalInv n (fun k => toG (segalMap (realNerve M).sSet n x k))
      invFun := fun {n} y => (realNerve M).segalInv n (fun k => invG (segalMap Y.sSet n y k))
      left_inv := fun {n} x => by
        rw [Y.segal_right_inv]
        have h : (fun k => invG (toG (segalMap (realNerve M).sSet n x k))) =
            segalMap (realNerve M).sSet n x := funext (fun k => hli _)
        rw [h, (realNerve M).segal_left_inv]
      right_inv := fun {n} y => by
        rw [(realNerve M).segal_right_inv]
        have h : (fun k => toG (invG (segalMap Y.sSet n y k))) = segalMap Y.sSet n y :=
          funext (fun k => hri _)
        rw [h, Y.segal_left_inv]
      map_toFun := fun {m n} f x => by
        rw [← Y.segal_left_inv m (Y.sSet.map f _)]
        congr 1; funext k
        simp only [segalMap, ← Y.sSet.map_comp]
        let a := (f.toFun ⟨k.val, by omega⟩).val
        let b := (f.toFun ⟨k.val + 1, by omega⟩).val
        have hab : a ≤ b := f.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.le_succ k.val)
        have hb : b ≤ n := Nat.le_of_lt_succ (f.toFun ⟨k.val + 1, by omega⟩).isLt
        have hcomp : SimplexMap.comp f (spineMap m k) = mkSimplex1 n a (a + (b - a)) (by omega) (by omega) := by
          apply simplexMap_ext; intro i; rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero => apply Fin.ext; rfl
          | succ i' =>
            have hi' : i' = 0 := by omega
            subst hi'; apply Fin.ext
            change (f.toFun ⟨k.val + 1, by omega⟩).val = a + (b - a)
            dsimp only [a, b]; omega
        rw [hcomp, segal_map_mkSimplex1 Y _ a (b - a) (by omega), Y.segal_right_inv]
        have hX : (realNerve M).sSet.map (spineMap m k) ((realNerve M).sSet.map f x) =
            (realNerve M).sSet.map (mkSimplex1 n a (a + (b - a)) (by omega) (by omega)) x := by
          rw [← (realNerve M).sSet.map_comp, hcomp]
        rw [hX, segal_map_mkSimplex1 (realNerve M) x a (b - a) (by omega)]
        exact prodLen_map (M := extractedMonoid (realNerve M)) (N := extractedMonoid Y) toG h1 hm
          (segalMap (realNerve M).sSet n x) a (b - a) (by omega)
      tau_toFun := fun {n} x => by
        rw [← Y.segal_left_inv n (Y.sSet.tau _)]
        congr 1; rw [segalMap_tau (realNerve M), segalMap_tau Y, Y.segal_right_inv]
        funext k
        simp only [segalTargetTau, htau]
    }⟩

/-! ### Part 1C: Edgewise Subdivision & `Ω^σ(B_R M)^{C_2} ≃ M^τ` -/

private theorem antiInvGroup_tau_inv (M : AntiInvGroup) (a : M.Carrier) :
    M.tau (M.inv a) = M.inv (M.tau a) := by
  have h1 : M.mul (M.tau (M.inv a)) (M.tau a) = M.one := by
    rw [← M.tau_mul, M.mul_right_inv, M.tau_one]
  calc M.tau (M.inv a) = M.mul (M.tau (M.inv a)) M.one := (M.mul_one _).symm
    _ = M.mul (M.tau (M.inv a)) (M.mul (M.tau a) (M.inv (M.tau a))) := by rw [M.mul_right_inv]
    _ = M.mul (M.mul (M.tau (M.inv a)) (M.tau a)) (M.inv (M.tau a)) := (M.mul_assoc _ _ _).symm
    _ = M.inv (M.tau a) := by rw [h1, M.one_mul]

private theorem antiInvGroup_inv_mul (M : AntiInvGroup) (a b : M.Carrier) :
    M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
  have h1 : M.mul (M.mul (M.inv b) (M.inv a)) (M.mul a b) = M.one := by
    rw [M.mul_assoc, ← M.mul_assoc (M.inv a) a b, M.mul_left_inv, M.one_mul, M.mul_left_inv]
  calc M.inv (M.mul a b) = M.mul M.one (M.inv (M.mul a b)) := (M.one_mul _).symm
    _ = M.mul (M.mul (M.mul (M.inv b) (M.inv a)) (M.mul a b)) (M.inv (M.mul a b)) := by rw [h1]
    _ = M.mul (M.mul (M.inv b) (M.inv a)) (M.mul (M.mul a b) (M.inv (M.mul a b))) := M.mul_assoc _ _ _
    _ = M.mul (M.inv b) (M.inv a) := by rw [M.mul_right_inv, M.mul_one]

private theorem antiInvGroup_inv_one (M : AntiInvGroup) : M.inv M.one = M.one := by
  calc M.inv M.one = M.mul (M.inv M.one) M.one := (M.mul_one _).symm
    _ = M.one := M.mul_left_inv M.one

private theorem part1C (M : AntiInvGroup) :
    ∃ X : SegalRealSpace,
      (∃ (e0 : symElems M.toAntiInvMonoid → realFix0 X.sSet)
         (e0Inv : realFix0 X.sSet → symElems M.toAntiInvMonoid),
        (∀ g, e0Inv (e0 g) = g) ∧ (∀ x, e0 (e0Inv x) = x) ∧
        ∃ (e1 : M.Carrier × symElems M.toAntiInvMonoid → realFix1 X.sSet)
          (e1Inv : realFix1 X.sSet → M.Carrier × symElems M.toAntiInvMonoid),
          (∀ p, e1Inv (e1 p) = p) ∧ (∀ y, e1 (e1Inv y) = y) ∧
          (∀ (a : M.Carrier) (g : symElems M.toAntiInvMonoid),
            X.sSet.map edgewiseFace0 (e1 (a, g)).val = (e0 g).val ∧
            X.sSet.map edgewiseFace1 (e1 (a, g)).val =
              (e0 (twistedConj M.toAntiInvMonoid a g)).val)) ∧
      (∃ (toSym : Quot (sigmaLoopRel M) → symElems M.toAntiInvMonoid)
         (ofSym : symElems M.toAntiInvMonoid → Quot (sigmaLoopRel M)),
        (∀ q, ofSym (toSym q) = q) ∧ (∀ g, toSym (ofSym g) = g)) := by
  refine ⟨realNerve M.toAntiInvMonoid, ?_, ?_⟩
  · let e0 : symElems M.toAntiInvMonoid → realFix0 (realNerve M.toAntiInvMonoid).sSet :=
      fun g => ⟨fun _ => g.val, funext (fun _ => g.property)⟩
    let e0Inv : realFix0 (realNerve M.toAntiInvMonoid).sSet → symElems M.toAntiInvMonoid :=
      fun x => ⟨x.val ⟨0, Nat.zero_lt_one⟩, congrFun x.property ⟨0, Nat.zero_lt_one⟩⟩
    let e1 : M.Carrier × symElems M.toAntiInvMonoid → realFix1 (realNerve M.toAntiInvMonoid).sSet :=
      fun p => ⟨fun k => if k.val = 0 then p.1 else if k.val = 1 then p.2.val else M.tau p.1, by
        funext k; rcases k with ⟨kv, hkv⟩
        cases kv with
        | zero => simp [realNerve, realNerveSSet, M.tau_invol]
        | succ k' =>
          cases k' with
          | zero => simp [realNerve, realNerveSSet, p.2.property]
          | succ k'' =>
            have hk'' : k'' = 0 := by omega
            subst hk''; simp [realNerve, realNerveSSet]⟩
    let e1Inv : realFix1 (realNerve M.toAntiInvMonoid).sSet → M.Carrier × symElems M.toAntiInvMonoid :=
      fun y => (y.val ⟨0, by omega⟩, ⟨y.val ⟨1, by omega⟩, congrFun y.property ⟨1, by omega⟩⟩)
    refine ⟨e0, e0Inv, fun g => Subtype.ext rfl, ?_, e1, e1Inv, ?_, ?_, ?_⟩
    · intro x; apply Subtype.ext; funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]
    · intro p; cases p with | mk a g => rfl
    · intro y; apply Subtype.ext; funext k
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' =>
          have hk'' : k'' = 0 := by omega
          subst hk''
          have h0 := congrFun y.property ⟨0, by omega⟩
          have h2 := congrFun y.property ⟨2, by omega⟩
          exact h2
    · intro a g; constructor
      · funext k
        have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
        subst hk
        exact M.mul_one g.val
      · funext k
        have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
        subst hk
        change M.mul a (M.mul g.val (M.mul (M.tau a) M.one)) = M.mul (M.mul a g.val) (M.tau a)
        rw [M.mul_one, M.mul_assoc]
  · let toSymAux : symElems M.toAntiInvMonoid × M.Carrier → symElems M.toAntiInvMonoid :=
      fun p => ⟨M.mul (M.mul (M.inv p.2) p.1.val) (M.tau (M.inv p.2)), by
        rw [M.tau_mul, M.tau_mul, M.tau_invol, p.1.property, M.mul_assoc]⟩
    have htoSym : ∀ p q, sigmaLoopRel M p q → toSymAux p = toSymAux q := by
      rintro ⟨g, m⟩ ⟨g', m'⟩ ⟨a, hg, hm⟩
      apply Subtype.ext
      dsimp only [toSymAux] at hg hm ⊢
      have hgv : g'.val = M.mul (M.mul a g.val) (M.tau a) := (congrArg Subtype.val hg).symm
      rw [hgv, ← hm, antiInvGroup_inv_mul, M.tau_mul, antiInvGroup_tau_inv M a]
      calc M.mul (M.mul (M.inv m) g.val) (M.tau (M.inv m))
          = M.mul (M.mul (M.inv m) (M.mul M.one g.val)) (M.mul M.one (M.tau (M.inv m))) := by
              rw [M.one_mul, M.one_mul]
        _ = M.mul (M.mul (M.inv m) (M.mul (M.mul (M.inv a) a) g.val))
              (M.mul (M.mul (M.tau a) (M.inv (M.tau a))) (M.tau (M.inv m))) := by
              rw [M.mul_left_inv, M.mul_right_inv]
        _ = M.mul (M.mul (M.mul (M.inv m) (M.inv a)) (M.mul (M.mul a g.val) (M.tau a)))
              (M.mul (M.inv (M.tau a)) (M.tau (M.inv m))) := by
              simp only [M.mul_assoc]
    let toSym : Quot (sigmaLoopRel M) → symElems M.toAntiInvMonoid :=
      Quot.lift toSymAux htoSym
    let ofSym : symElems M.toAntiInvMonoid → Quot (sigmaLoopRel M) :=
      fun g => Quot.mk (sigmaLoopRel M) (g, M.one)
    refine ⟨toSym, ofSym, ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ p =>
        rcases p with ⟨g, m⟩
        apply Quot.sound
        refine ⟨m, ?_, M.mul_one m⟩
        apply Subtype.ext
        dsimp only [twistedConj, toSymAux]
        calc M.mul (M.mul m (M.mul (M.mul (M.inv m) g.val) (M.tau (M.inv m)))) (M.tau m)
            = M.mul (M.mul (M.mul m (M.inv m)) g.val) (M.mul (M.tau (M.inv m)) (M.tau m)) := by
                simp only [M.mul_assoc]
          _ = M.mul (M.mul M.one g.val) (M.tau (M.mul m (M.inv m))) := by
                congr 1
                · rw [M.mul_right_inv]
                · rw [← M.tau_mul]
          _ = g.val := by
                have hmr : M.mul m (M.inv m) = M.one := M.mul_right_inv m
                rw [hmr, M.tau_one, M.one_mul, M.mul_one]
    · intro g
      apply Subtype.ext
      dsimp only [toSym, ofSym, toSymAux]
      rw [antiInvGroup_inv_one, M.one_mul, M.tau_one, M.mul_one]

/-! ### Part 2: Equivariant Eckmann–Hilton for `MixedSegalSpace p q` & Separation -/

private theorem eqRec_heq {α : Type} {P : α → Type} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private theorem tau_eqRec {p q : Nat} (X : MixedC2MSset p q) {u v : Fin (p + q) → Nat}
    (h : u = v) (x : X.obj u) :
    X.tau (h ▸ x) = h ▸ X.tau x := by
  subst h; rfl

private theorem rev_eqRec {m n₁ n₂ : Nat} (h : n₁ = n₂) (f : SimplexMap m n₁) :
    (h ▸ f).rev = h ▸ f.rev := by
  subst h; rfl

private theorem mapAt_eqRec_heq {p q : Nat} (X : MixedC2MSset p q) (i : Fin (p + q))
    {u v : Fin (p + q) → Nat} (huv : u = v) {m : Nat}
    (f : SimplexMap m (u i)) (g : SimplexMap m (v i)) (hfg : HEq f g)
    (x : X.obj u) (y : X.obj v) (hxy : HEq x y) :
    HEq (X.mapAt i f x) (X.mapAt i g y) := by
  subst huv; cases hfg; cases hxy; rfl

private theorem mapAt_comm_heq {p q : Nat} (X : MixedC2MSset p q)
    {v : Fin (p + q) → Nat} (i j : Fin (p + q)) (hij : i ≠ j)
    {m₁ m₂ : Nat} (f : SimplexMap m₁ (v i)) (g : SimplexMap m₂ (v j)) (x : X.obj v)
    (hvi : updateDim v j m₂ i = v i) (hvj : updateDim v i m₁ j = v j) :
    HEq (X.mapAt j (hvj.symm ▸ g) (X.mapAt i f x))
        (X.mapAt i (hvi.symm ▸ f) (X.mapAt j g x)) := by
  have heq : updateDim (updateDim v i m₁) j m₂ = updateDim (updateDim v j m₂) i m₁ := by
    funext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [updateDim, hki, hkj, hij, hij.symm]
  rw [← X.mapAt_comm i j hij f g x heq hvi hvj]
  exact (eqRec_heq heq _).symm

private theorem mapAt_comp_heq {p q : Nat} (X : MixedC2MSset p q)
    {v : Fin (p + q) → Nat} (i : Fin (p + q)) {k m : Nat}
    (f : SimplexMap k m) (g : SimplexMap m (v i)) (x : X.obj v)
    (hm : updateDim v i m i = m) :
    HEq (X.mapAt i (hm.symm ▸ f) (X.mapAt i g x))
        (X.mapAt i (SimplexMap.comp g f) x) := by
  have heq : updateDim (updateDim v i m) i k = updateDim v i k := by
    funext j; by_cases h : j = i <;> simp [updateDim, h]
  rw [← X.mapAt_comp i f g x hm heq]
  exact (eqRec_heq heq _).symm

private theorem mapAt_id_heq {p q : Nat} (X : MixedC2MSset p q)
    {v : Fin (p + q) → Nat} (i : Fin (p + q)) (x : X.obj v) :
    HEq (X.mapAt i (SimplexMap.id (v i)) x) x := by
  have heq : updateDim v i (v i) = v := by
    funext j; by_cases h : j = i <;> simp [updateDim, h]
  exact (eqRec_heq heq _).symm.trans (heq_of_eq (X.mapAt_id i x heq))

private theorem mixed_one_mul {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (a : X.mSet.obj (allOnes (p + q))) :
    mixedMul X i (mixedUnit X i) a = a := by
  let v2 := updateDim (allOnes (p + q)) i 2
  let v0 := updateDim (allOnes (p + q)) i 0
  have hv2 : v2 i = 2 := by simp [v2, updateDim]
  have hv0 : v0 i = 0 := by simp [v0, updateDim]
  have h12 : updateDim v2 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v2, updateDim, allOnes, h]
  have h10 : updateDim v0 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v0, updateDim, allOnes, h]
  have h1s : allOnes (p + q) i = 1 := rfl
  let y : X.mSet.obj v2 := X.mSet.mapAt i (h1s.symm ▸ s0Map) a
  have hy : y = X.segal2Inv v2 i hv2 (h12.symm ▸ mixedUnit X i, h12.symm ▸ a) := by
    rw [← X.segal2_left_inv v2 i hv2 y]
    congr 1; apply Prod.ext
    · apply eq_of_heq
      have hsc : SimplexMap.comp (h1s.symm ▸ s0Map) (spineMap 2 ⟨0, by omega⟩) =
          SimplexMap.comp (h1s.symm ▸ pt0Map) degen0Map := by
        apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv with
        | zero => rfl
        | succ j' => have hj0 : j' = 0 := (by omega); subst hj0; rfl
      have hpt : X.mSet.mapAt i (h1s.symm ▸ pt0Map) a = X.pt0At v0 i hv0 := X.pt0At_uniq v0 i hv0 _
      have ha1 := mapAt_comp_heq X.mSet i (spineMap 2 ⟨0, by omega⟩) (h1s.symm ▸ s0Map) a hv2
      have ha2 := mapAt_comp_heq X.mSet i degen0Map (h1s.symm ▸ pt0Map) a hv0
      rw [hsc] at ha1; rw [hpt] at ha2
      exact ha1.trans (ha2.symm.trans ((eqRec_heq h10 _).symm.trans (eqRec_heq h12.symm _).symm))
    · apply eq_of_heq
      have hsc : SimplexMap.comp (h1s.symm ▸ s0Map) (spineMap 2 ⟨1, by omega⟩) =
          SimplexMap.id (allOnes (p + q) i) := by
        apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv with
        | zero => rfl
        | succ j' => have hj0 : j' = 0 := (by omega); subst hj0; rfl
      have ha1 := mapAt_comp_heq X.mSet i (spineMap 2 ⟨1, by omega⟩) (h1s.symm ▸ s0Map) a hv2
      rw [hsc] at ha1
      exact ha1.trans ((mapAt_id_heq X.mSet i a).trans (eqRec_heq h12.symm a).symm)
  dsimp only [mixedMul]
  rw [← hy]
  apply eq_of_heq
  have hsc : SimplexMap.comp (h1s.symm ▸ s0Map) compFaceMap = SimplexMap.id (allOnes (p + q) i) := by
    apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv with
    | zero => rfl
    | succ j' => have hj0 : j' = 0 := (by omega); subst hj0; rfl
  have ha1 := mapAt_comp_heq X.mSet i compFaceMap (h1s.symm ▸ s0Map) a hv2
  rw [hsc] at ha1
  exact (eqRec_heq h12 _).trans (ha1.trans (mapAt_id_heq X.mSet i a))

private theorem mixed_mul_one {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (a : X.mSet.obj (allOnes (p + q))) :
    mixedMul X i a (mixedUnit X i) = a := by
  let v2 := updateDim (allOnes (p + q)) i 2
  let v0 := updateDim (allOnes (p + q)) i 0
  have hv2 : v2 i = 2 := by simp [v2, updateDim]
  have hv0 : v0 i = 0 := by simp [v0, updateDim]
  have h12 : updateDim v2 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v2, updateDim, allOnes, h]
  have h10 : updateDim v0 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v0, updateDim, allOnes, h]
  have h1s : allOnes (p + q) i = 1 := rfl
  let y : X.mSet.obj v2 := X.mSet.mapAt i (h1s.symm ▸ s1Map) a
  have hy : y = X.segal2Inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ mixedUnit X i) := by
    rw [← X.segal2_left_inv v2 i hv2 y]
    congr 1; apply Prod.ext
    · apply eq_of_heq
      have hsc : SimplexMap.comp (h1s.symm ▸ s1Map) (spineMap 2 ⟨0, by omega⟩) =
          SimplexMap.id (allOnes (p + q) i) := by
        apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv with
        | zero => rfl
        | succ j' => have hj0 : j' = 0 := (by omega); subst hj0; rfl
      have ha1 := mapAt_comp_heq X.mSet i (spineMap 2 ⟨0, by omega⟩) (h1s.symm ▸ s1Map) a hv2
      rw [hsc] at ha1
      exact ha1.trans ((mapAt_id_heq X.mSet i a).trans (eqRec_heq h12.symm a).symm)
    · apply eq_of_heq
      have hsc : SimplexMap.comp (h1s.symm ▸ s1Map) (spineMap 2 ⟨1, by omega⟩) =
          SimplexMap.comp (h1s.symm ▸ pt1Map) degen0Map := by
        apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv with
        | zero => rfl
        | succ j' => have hj0 : j' = 0 := (by omega); subst hj0; rfl
      have hpt : X.mSet.mapAt i (h1s.symm ▸ pt1Map) a = X.pt0At v0 i hv0 := X.pt0At_uniq v0 i hv0 _
      have ha1 := mapAt_comp_heq X.mSet i (spineMap 2 ⟨1, by omega⟩) (h1s.symm ▸ s1Map) a hv2
      have ha2 := mapAt_comp_heq X.mSet i degen0Map (h1s.symm ▸ pt1Map) a hv0
      rw [hsc] at ha1; rw [hpt] at ha2
      exact ha1.trans (ha2.symm.trans ((eqRec_heq h10 _).symm.trans (eqRec_heq h12.symm _).symm))
  dsimp only [mixedMul]
  rw [← hy]
  apply eq_of_heq
  have hsc : SimplexMap.comp (h1s.symm ▸ s1Map) compFaceMap = SimplexMap.id (allOnes (p + q) i) := by
    apply simplexMap_ext; intro j; rcases j with ⟨jv, hjv⟩; cases jv with
    | zero => rfl
    | succ j' => have hj0 : j' = 0 := (by omega); subst hj0; rfl
  have ha1 := mapAt_comp_heq X.mSet i compFaceMap (h1s.symm ▸ s1Map) a hv2
  rw [hsc] at ha1
  exact (eqRec_heq h12 _).trans (ha1.trans (mapAt_id_heq X.mSet i a))

private theorem mixed_mapAt_comm {p q : Nat} (X : MixedC2MSset p q)
    {v : Fin (p + q) → Nat} (i j : Fin (p + q)) (hij : i ≠ j)
    (hvi : v i = 2) (hvj : v j = 2)
    (f g : SimplexMap 1 2) (x : X.obj v) :
    HEq (X.mapAt i ((by simp [updateDim, hij, hvi] : updateDim v j 1 i = 2).symm ▸ f)
          (X.mapAt j (hvj.symm ▸ g) x))
        (X.mapAt j ((by simp [updateDim, hij.symm, hvj] : updateDim v i 1 j = 2).symm ▸ g)
          (X.mapAt i (hvi.symm ▸ f) x)) := by
  have hvi' : updateDim v j 1 i = v i := by simp [updateDim, hij]
  have hvj' : updateDim v i 1 j = v j := by simp [updateDim, hij.symm]
  have h1 : HEq (X.mapAt i ((by simp [updateDim, hij, hvi] : updateDim v j 1 i = 2).symm ▸ f)
        (X.mapAt j (hvj.symm ▸ g) x))
      (X.mapAt i (hvi'.symm ▸ (hvi.symm ▸ f)) (X.mapAt j (hvj.symm ▸ g) x)) :=
    mapAt_eqRec_heq X i rfl _ _
      ((eqRec_heq _ f).trans ((eqRec_heq hvi.symm f).symm.trans (eqRec_heq hvi'.symm _).symm))
      _ _ HEq.rfl
  have h2 : HEq (X.mapAt j (hvj'.symm ▸ (hvj.symm ▸ g)) (X.mapAt i (hvi.symm ▸ f) x))
      (X.mapAt j ((by simp [updateDim, hij.symm, hvj] : updateDim v i 1 j = 2).symm ▸ g)
        (X.mapAt i (hvi.symm ▸ f) x)) :=
    mapAt_eqRec_heq X j rfl _ _
      ((eqRec_heq hvj'.symm _).trans ((eqRec_heq hvj.symm g).trans (eqRec_heq _ g).symm))
      _ _ HEq.rfl
  exact h1.trans ((mapAt_comm_heq X i j hij (hvi.symm ▸ f) (hvj.symm ▸ g) x hvi' hvj').symm.trans h2)

private theorem mixed_interchange {p q : Nat} (X : MixedSegalSpace p q)
    (i j : Fin (p + q)) (hij : i ≠ j) (a b c d : X.mSet.obj (allOnes (p + q))) :
    mixedMul X i (mixedMul X j a b) (mixedMul X j c d) =
      mixedMul X j (mixedMul X i a c) (mixedMul X i b d) := by
  let vi := updateDim (allOnes (p + q)) i 2
  let vj := updateDim (allOnes (p + q)) j 2
  let vij := updateDim vi j 2
  have hvi : vi i = 2 := by simp [vi, updateDim]
  have hvj : vj j = 2 := by simp [vj, updateDim]
  have hviji : vij i = 2 := by simp [vij, vi, updateDim, hij]
  have hvijj : vij j = 2 := by simp [vij, updateDim]
  have h_vij_i : updateDim vij i 1 = vj := by
    funext k; by_cases hkj : k = j
    · subst hkj; simp [vij, vi, vj, updateDim, hij.symm]
    · by_cases hki : k = i <;> simp [vij, vi, vj, updateDim, allOnes, hki, hkj, hij]
  have h_vij_j : updateDim vij j 1 = vi := by
    funext k; by_cases hkj : k = j
    · subst hkj; simp [vij, vi, updateDim, allOnes, hij.symm]
    · simp [vij, vi, updateDim, hkj]
  have h_vi_i : updateDim vi i 1 = allOnes (p + q) := by
    funext k; by_cases hk : k = i <;> simp [vi, updateDim, allOnes, hk]
  have h_vj_j : updateDim vj j 1 = allOnes (p + q) := by
    funext k; by_cases hk : k = j <;> simp [vj, updateDim, allOnes, hk]
  let ab : X.mSet.obj vj := X.segal2Inv vj j hvj (h_vj_j.symm ▸ a, h_vj_j.symm ▸ b)
  let cd : X.mSet.obj vj := X.segal2Inv vj j hvj (h_vj_j.symm ▸ c, h_vj_j.symm ▸ d)
  let z : X.mSet.obj vij := X.segal2Inv vij i hviji (h_vij_i.symm ▸ ab, h_vij_i.symm ▸ cd)
  have hz_i0 : X.mSet.mapAt i (hviji.symm ▸ spineMap 2 ⟨0, by omega⟩) z = h_vij_i.symm ▸ ab :=
    congrArg Prod.fst (X.segal2_right_inv vij i hviji (h_vij_i.symm ▸ ab, h_vij_i.symm ▸ cd))
  have hz_i1 : X.mSet.mapAt i (hviji.symm ▸ spineMap 2 ⟨1, by omega⟩) z = h_vij_i.symm ▸ cd :=
    congrArg Prod.snd (X.segal2_right_inv vij i hviji (h_vij_i.symm ▸ ab, h_vij_i.symm ▸ cd))
  have h_comm_ij : ∀ (f g : SimplexMap 1 2),
      HEq (X.mSet.mapAt i (hvi.symm ▸ f) (h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ g) z))
          (X.mSet.mapAt j (hvj.symm ▸ g) (h_vij_i ▸ X.mSet.mapAt i (hviji.symm ▸ f) z)) := fun f g =>
    (mapAt_eqRec_heq X.mSet i h_vij_j.symm _ _
      ((eqRec_heq hvi.symm f).trans (eqRec_heq _ f).symm) _ _ (eqRec_heq h_vij_j _)).trans
    ((mixed_mapAt_comm X.mSet i j hij hviji hvijj f g z).trans
      (mapAt_eqRec_heq X.mSet j h_vij_i _ _
        ((eqRec_heq _ g).trans (eqRec_heq hvj.symm g).symm) _ _ (eqRec_heq h_vij_i _).symm))
  have h_zj : h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ compFaceMap) z =
      X.segal2Inv vi i hvi (h_vi_i.symm ▸ mixedMul X j a b, h_vi_i.symm ▸ mixedMul X j c d) := by
    rw [← X.segal2_left_inv vi i hvi (h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ compFaceMap) z)]
    congr 1; apply Prod.ext
    · apply eq_of_heq
      refine (h_comm_ij (spineMap 2 ⟨0, by omega⟩) compFaceMap).trans ?_
      rw [hz_i0]
      have h1 : h_vij_i ▸ h_vij_i.symm ▸ ab = ab := eq_of_heq ((eqRec_heq h_vij_i _).trans (eqRec_heq h_vij_i.symm _))
      rw [h1]
      exact (eqRec_heq h_vj_j _).symm.trans (eqRec_heq h_vi_i.symm _).symm
    · apply eq_of_heq
      refine (h_comm_ij (spineMap 2 ⟨1, by omega⟩) compFaceMap).trans ?_
      rw [hz_i1]
      have h1 : h_vij_i ▸ h_vij_i.symm ▸ cd = cd := eq_of_heq ((eqRec_heq h_vij_i _).trans (eqRec_heq h_vij_i.symm _))
      rw [h1]
      exact (eqRec_heq h_vj_j _).symm.trans (eqRec_heq h_vi_i.symm _).symm
  have hab0 : X.mSet.mapAt j (hvj.symm ▸ spineMap 2 ⟨0, by omega⟩) ab = h_vj_j.symm ▸ a :=
    congrArg Prod.fst (X.segal2_right_inv vj j hvj (h_vj_j.symm ▸ a, h_vj_j.symm ▸ b))
  have hab1 : X.mSet.mapAt j (hvj.symm ▸ spineMap 2 ⟨1, by omega⟩) ab = h_vj_j.symm ▸ b :=
    congrArg Prod.snd (X.segal2_right_inv vj j hvj (h_vj_j.symm ▸ a, h_vj_j.symm ▸ b))
  have hcd0 : X.mSet.mapAt j (hvj.symm ▸ spineMap 2 ⟨0, by omega⟩) cd = h_vj_j.symm ▸ c :=
    congrArg Prod.fst (X.segal2_right_inv vj j hvj (h_vj_j.symm ▸ c, h_vj_j.symm ▸ d))
  have hcd1 : X.mSet.mapAt j (hvj.symm ▸ spineMap 2 ⟨1, by omega⟩) cd = h_vj_j.symm ▸ d :=
    congrArg Prod.snd (X.segal2_right_inv vj j hvj (h_vj_j.symm ▸ c, h_vj_j.symm ▸ d))
  have h_zj0 : h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ spineMap 2 ⟨0, by omega⟩) z =
      X.segal2Inv vi i hvi (h_vi_i.symm ▸ a, h_vi_i.symm ▸ c) := by
    rw [← X.segal2_left_inv vi i hvi (h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ spineMap 2 ⟨0, by omega⟩) z)]
    congr 1; apply Prod.ext
    · apply eq_of_heq
      refine (h_comm_ij (spineMap 2 ⟨0, by omega⟩) (spineMap 2 ⟨0, by omega⟩)).trans ?_
      rw [hz_i0]
      have h1 : h_vij_i ▸ h_vij_i.symm ▸ ab = ab := eq_of_heq ((eqRec_heq h_vij_i _).trans (eqRec_heq h_vij_i.symm _))
      rw [h1, hab0]
      exact (eqRec_heq h_vj_j.symm a).trans (eqRec_heq h_vi_i.symm a).symm
    · apply eq_of_heq
      refine (h_comm_ij (spineMap 2 ⟨1, by omega⟩) (spineMap 2 ⟨0, by omega⟩)).trans ?_
      rw [hz_i1]
      have h1 : h_vij_i ▸ h_vij_i.symm ▸ cd = cd := eq_of_heq ((eqRec_heq h_vij_i _).trans (eqRec_heq h_vij_i.symm _))
      rw [h1, hcd0]
      exact (eqRec_heq h_vj_j.symm c).trans (eqRec_heq h_vi_i.symm c).symm
  have h_zj1 : h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ spineMap 2 ⟨1, by omega⟩) z =
      X.segal2Inv vi i hvi (h_vi_i.symm ▸ b, h_vi_i.symm ▸ d) := by
    rw [← X.segal2_left_inv vi i hvi (h_vij_j ▸ X.mSet.mapAt j (hvijj.symm ▸ spineMap 2 ⟨1, by omega⟩) z)]
    congr 1; apply Prod.ext
    · apply eq_of_heq
      refine (h_comm_ij (spineMap 2 ⟨0, by omega⟩) (spineMap 2 ⟨1, by omega⟩)).trans ?_
      rw [hz_i0]
      have h1 : h_vij_i ▸ h_vij_i.symm ▸ ab = ab := eq_of_heq ((eqRec_heq h_vij_i _).trans (eqRec_heq h_vij_i.symm _))
      rw [h1, hab1]
      exact (eqRec_heq h_vj_j.symm b).trans (eqRec_heq h_vi_i.symm b).symm
    · apply eq_of_heq
      refine (h_comm_ij (spineMap 2 ⟨1, by omega⟩) (spineMap 2 ⟨1, by omega⟩)).trans ?_
      rw [hz_i1]
      have h1 : h_vij_i ▸ h_vij_i.symm ▸ cd = cd := eq_of_heq ((eqRec_heq h_vij_i _).trans (eqRec_heq h_vij_i.symm _))
      rw [h1, hcd1]
      exact (eqRec_heq h_vj_j.symm d).trans (eqRec_heq h_vi_i.symm d).symm
  have h_zi : h_vij_i ▸ X.mSet.mapAt i (hviji.symm ▸ compFaceMap) z =
      X.segal2Inv vj j hvj (h_vj_j.symm ▸ mixedMul X i a c, h_vj_j.symm ▸ mixedMul X i b d) := by
    rw [← X.segal2_left_inv vj j hvj (h_vij_i ▸ X.mSet.mapAt i (hviji.symm ▸ compFaceMap) z)]
    congr 1; apply Prod.ext
    · apply eq_of_heq
      refine (h_comm_ij compFaceMap (spineMap 2 ⟨0, by omega⟩)).symm.trans ?_
      rw [h_zj0]
      exact (eqRec_heq h_vi_i _).symm.trans (eqRec_heq h_vj_j.symm _).symm
    · apply eq_of_heq
      refine (h_comm_ij compFaceMap (spineMap 2 ⟨1, by omega⟩)).symm.trans ?_
      rw [h_zj1]
      exact (eqRec_heq h_vi_i _).symm.trans (eqRec_heq h_vj_j.symm _).symm
  change h_vi_i ▸ X.mSet.mapAt i (hvi.symm ▸ compFaceMap)
      (X.segal2Inv vi i hvi (h_vi_i.symm ▸ mixedMul X j a b, h_vi_i.symm ▸ mixedMul X j c d)) =
    h_vj_j ▸ X.mSet.mapAt j (hvj.symm ▸ compFaceMap)
      (X.segal2Inv vj j hvj (h_vj_j.symm ▸ mixedMul X i a c, h_vj_j.symm ▸ mixedMul X i b d))
  rw [← h_zj, ← h_zi]
  apply eq_of_heq
  exact (eqRec_heq h_vi_i _).trans ((h_comm_ij compFaceMap compFaceMap).trans (eqRec_heq h_vj_j _).symm)

private theorem mixed_tau_triv {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (hi : i.val < p) (a b : X.mSet.obj (allOnes (p + q))) :
    X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b) := by
  let v2 := updateDim (allOnes (p + q)) i 2
  have hv2 : v2 i = 2 := by simp [v2, updateDim]
  have h12 : updateDim v2 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v2, updateDim, allOnes, h]
  let z := X.segal2Inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ b)
  have htz : X.mSet.tau z = X.segal2Inv v2 i hv2 (h12.symm ▸ X.mSet.tau a, h12.symm ▸ X.mSet.tau b) := by
    rw [← X.segal2_left_inv v2 i hv2 (X.mSet.tau z)]
    congr 1; apply Prod.ext
    · simp only [mixedSegal2, X.mSet.mapAt_tau_triv i hi]
      have h0 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) z = h12.symm ▸ a :=
        congrArg Prod.fst (X.segal2_right_inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ b))
      rw [h0, tau_eqRec]
    · simp only [mixedSegal2, X.mSet.mapAt_tau_triv i hi]
      have h1 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) z = h12.symm ▸ b :=
        congrArg Prod.snd (X.segal2_right_inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ b))
      rw [h1, tau_eqRec]
  dsimp only [mixedMul]
  rw [tau_eqRec]
  congr 1
  have h := X.mSet.mapAt_tau_triv i hi (hv2.symm ▸ compFaceMap) z
  rw [htz] at h
  exact h.symm

private theorem mixed_tau_sign {p q : Nat} (X : MixedSegalSpace p q) (i : Fin (p + q))
    (hi : p ≤ i.val) (a b : X.mSet.obj (allOnes (p + q))) :
    X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau b) (X.mSet.tau a) := by
  let v2 := updateDim (allOnes (p + q)) i 2
  have hv2 : v2 i = 2 := by simp [v2, updateDim]
  have h12 : updateDim v2 i 1 = allOnes (p + q) := by
    funext j; by_cases h : j = i <;> simp [v2, updateDim, allOnes, h]
  let z := X.segal2Inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ b)
  have hrev0 : (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩).rev = hv2.symm ▸ spineMap 2 ⟨1, by omega⟩ := by
    rw [rev_eqRec, spineMap_rev]; rfl
  have hrev1 : (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩).rev = hv2.symm ▸ spineMap 2 ⟨0, by omega⟩ := by
    rw [rev_eqRec, spineMap_rev]; rfl
  have hrevC : (hv2.symm ▸ compFaceMap).rev = hv2.symm ▸ compFaceMap := by
    rw [rev_eqRec, compFaceMap_rev]
  have htz : X.mSet.tau z = X.segal2Inv v2 i hv2 (h12.symm ▸ X.mSet.tau b, h12.symm ▸ X.mSet.tau a) := by
    rw [← X.segal2_left_inv v2 i hv2 (X.mSet.tau z)]
    congr 1; apply Prod.ext
    · simp only [mixedSegal2, X.mSet.mapAt_tau_sign i hi, hrev0]
      have h1 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨1, by omega⟩) z = h12.symm ▸ b :=
        congrArg Prod.snd (X.segal2_right_inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ b))
      rw [h1, tau_eqRec]
    · simp only [mixedSegal2, X.mSet.mapAt_tau_sign i hi, hrev1]
      have h0 : X.mSet.mapAt i (hv2.symm ▸ spineMap 2 ⟨0, by omega⟩) z = h12.symm ▸ a :=
        congrArg Prod.fst (X.segal2_right_inv v2 i hv2 (h12.symm ▸ a, h12.symm ▸ b))
      rw [h0, tau_eqRec]
  dsimp only [mixedMul]
  rw [tau_eqRec]
  have h := X.mSet.mapAt_tau_sign i hi (hv2.symm ▸ compFaceMap) z
  rw [hrevC, htz] at h
  rw [← h]

private theorem part2A (p q : Nat) (h2 : 2 ≤ p + q) (X : MixedSegalSpace p q) :
    (∀ i j : Fin (p + q), mixedUnit X i = mixedUnit X j) ∧
    (∀ (i j : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X j a b) ∧
    (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X i b a) ∧
    (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b)) := by
  have hunit : ∀ i j : Fin (p + q), mixedUnit X i = mixedUnit X j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · calc mixedUnit X i
          = mixedMul X i (mixedUnit X i) (mixedUnit X i) := (mixed_one_mul X i _).symm
        _ = mixedMul X i (mixedMul X j (mixedUnit X j) (mixedUnit X i))
              (mixedMul X j (mixedUnit X i) (mixedUnit X j)) := by
            rw [mixed_one_mul X j, mixed_mul_one X j]
        _ = mixedMul X j (mixedMul X i (mixedUnit X j) (mixedUnit X i))
              (mixedMul X i (mixedUnit X i) (mixedUnit X j)) := mixed_interchange X i j hij _ _ _ _
        _ = mixedMul X j (mixedUnit X j) (mixedUnit X j) := by
            rw [mixed_mul_one X i, mixed_one_mul X i]
        _ = mixedUnit X j := mixed_one_mul X j _
  have hmul : ∀ (i j : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X j a b := by
    intro i j a b
    by_cases hij : i = j
    · subst hij; rfl
    · calc mixedMul X i a b
          = mixedMul X i (mixedMul X j a (mixedUnit X j)) (mixedMul X j (mixedUnit X j) b) := by
              rw [mixed_mul_one X j, mixed_one_mul X j]
        _ = mixedMul X j (mixedMul X i a (mixedUnit X j)) (mixedMul X i (mixedUnit X j) b) :=
              mixed_interchange X i j hij _ _ _ _
        _ = mixedMul X j a b := by
              rw [← hunit i j, mixed_mul_one X i, mixed_one_mul X i]
  have hcomm : ∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X i b a := by
    intro i a b
    let j : Fin (p + q) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro h; have := congrArg Fin.val h
      by_cases hi0 : i.val = 0 <;> simp [j, hi0] at this <;> omega
    calc mixedMul X i a b
        = mixedMul X i (mixedMul X j (mixedUnit X j) a) (mixedMul X j b (mixedUnit X j)) := by
            rw [mixed_one_mul X j, mixed_mul_one X j]
      _ = mixedMul X j (mixedMul X i (mixedUnit X j) b) (mixedMul X i a (mixedUnit X j)) :=
            mixed_interchange X i j hij _ _ _ _
      _ = mixedMul X j b a := by
            rw [← hunit i j, mixed_one_mul X i, mixed_mul_one X i]
      _ = mixedMul X i b a := (hmul i j b a).symm
  refine ⟨hunit, hmul, hcomm, fun i a b => ?_⟩
  by_cases hi : i.val < p
  · exact mixed_tau_triv X i hi a b
  · rw [mixed_tau_sign X i (by omega) a b, hcomm]

private inductive S3 where
  | e | r | r2 | s | sr | sr2

private def s3Mul : S3 → S3 → S3
  | .e, x => x
  | x, .e => x
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s => .sr
  | .r, .sr => .sr2
  | .r, .sr2 => .s
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s => .sr2
  | .r2, .sr => .s
  | .r2, .sr2 => .sr
  | .s, .r => .sr2
  | .s, .r2 => .sr
  | .s, .s => .e
  | .s, .sr => .r2
  | .s, .sr2 => .r
  | .sr, .r => .s
  | .sr, .r2 => .sr2
  | .sr, .s => .r
  | .sr, .sr => .e
  | .sr, .sr2 => .r2
  | .sr2, .r => .sr
  | .sr2, .r2 => .s
  | .sr2, .s => .r2
  | .sr2, .sr => .r
  | .sr2, .sr2 => .e

private def s3Inv : S3 → S3
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s => .s
  | .sr => .sr
  | .sr2 => .sr2

private def s3Group : AntiInvGroup where
  Carrier := S3
  mul := s3Mul
  one := .e
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  tau := s3Inv
  tau_invol a := by cases a <;> rfl
  tau_one := rfl
  tau_mul a b := by cases a <;> cases b <;> rfl
  inv := s3Inv
  mul_left_inv a := by cases a <;> rfl
  mul_right_inv a := by cases a <;> rfl

private theorem part2B :
    (∀ X : MixedSegalSpace 1 0, ∀ a b : X.mSet.obj (allOnes 1),
      X.mSet.tau (mixedMul X ⟨0, by omega⟩ a b) =
        mixedMul X ⟨0, by omega⟩ (X.mSet.tau a) (X.mSet.tau b)) ∧
    (∀ X : MixedSegalSpace 0 1, ∀ a b : X.mSet.obj (allOnes 1),
      X.mSet.tau (mixedMul X ⟨0, by omega⟩ a b) =
        mixedMul X ⟨0, by omega⟩ (X.mSet.tau b) (X.mSet.tau a)) ∧
    (∃ M : AntiInvGroup,
      (∃ a b : M.Carrier, M.tau (M.mul a b) ≠ M.mul (M.tau a) (M.tau b)) ∧
      (∃ X : SegalRealSpace,
        ∃ (toF : M.Carrier → X.sSet.obj 1) (invF : X.sSet.obj 1 → M.Carrier),
          (∀ a, invF (toF a) = a) ∧ (∀ b, toF (invF b) = b) ∧
          toF M.one = segalUnit X ∧
          (∀ a b, toF (M.mul a b) = segalMul X (toF a) (toF b)) ∧
          (∀ a, toF (M.tau a) = X.sSet.tau (toF a)))) := by
  refine ⟨fun X a b => mixed_tau_triv X ⟨0, by omega⟩ (by omega) a b,
          fun X a b => mixed_tau_sign X ⟨0, by omega⟩ (by omega) a b,
          s3Group, ?_, ?_⟩
  · refine ⟨S3.s, S3.r, ?_⟩
    intro h
    exact S3.noConfusion h
  · rcases part1B s3Group.toAntiInvMonoid with ⟨X, hX, _⟩
    exact ⟨X, hX⟩

/-! ### Part 3: Equivariant Segal–Shimakawa `Γ_G`-Space Recognition -/

private theorem pointedGMap_ext {G : FinGroup} {S T : FinPointedGSet G} {f g : PointedGMap S T}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private def trivPointedGSet (G : FinGroup) (n : Nat) : FinPointedGSet G where
  card := n
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl

private def projPointedGMap (G : FinGroup) (n : Nat) (k : Fin (trivPointedGSet G n).card) :
    PointedGMap (trivPointedGSet G n) (unitPointedGSet G) where
  toFun x := match x with | none => none | some y => if y = k then some ⟨0, Nat.zero_lt_one⟩ else none
  map_none := rfl
  map_act _ x := by dsimp only [trivPointedGSet, unitPointedGSet]; by_cases h : x = k <;> simp [h]

private def foldLeft3 (G : FinGroup) : PointedGMap (trivPointedGSet G 3) (twoPointedGSet G) where
  toFun x := match x with
    | none => none
    | some y => if y.val = 2 then some ⟨1, Nat.one_lt_two⟩ else some ⟨0, Nat.zero_lt_two⟩
  map_none := rfl
  map_act _ _ := by dsimp only [trivPointedGSet, twoPointedGSet]; split <;> rfl

private def foldRight3 (G : FinGroup) : PointedGMap (trivPointedGSet G 3) (twoPointedGSet G) where
  toFun x := match x with
    | none => none
    | some y => if y.val = 0 then some ⟨0, Nat.zero_lt_two⟩ else some ⟨1, Nat.one_lt_two⟩
  map_none := rfl
  map_act _ _ := by dsimp only [trivPointedGSet, twoPointedGSet]; split <;> rfl

private def fold3Map (G : FinGroup) : PointedGMap (trivPointedGSet G 3) (unitPointedGSet G) where
  toFun x := match x with | none => none | some _ => some ⟨0, Nat.zero_lt_one⟩
  map_none := rfl
  map_act _ _ := rfl

private def inl2Map (G : FinGroup) : PointedGMap (unitPointedGSet G) (twoPointedGSet G) where
  toFun x := match x with | none => none | some _ => some ⟨0, Nat.zero_lt_two⟩
  map_none := rfl
  map_act _ _ := rfl

private def inr2Map (G : FinGroup) : PointedGMap (unitPointedGSet G) (twoPointedGSet G) where
  toFun x := match x with | none => none | some _ => some ⟨1, Nat.one_lt_two⟩
  map_none := rfl
  map_act _ _ := rfl

private def swap2Map (G : FinGroup) : PointedGMap (twoPointedGSet G) (twoPointedGSet G) where
  toFun x := match x with
    | none => none
    | some y => if y.val = 0 then some ⟨1, Nat.one_lt_two⟩ else some ⟨0, Nat.zero_lt_two⟩
  map_none := rfl
  map_act _ _ := by dsimp only [twoPointedGSet]; split <;> rfl

private def proj2Map (G : FinGroup) (k : Fin (twoPointedGSet G).card) : PointedGMap (twoPointedGSet G) (unitPointedGSet G) where
  toFun x := match x with | none => none | some y => if y = k then some ⟨0, Nat.zero_lt_one⟩ else none
  map_none := rfl
  map_act _ x := by dsimp only [twoPointedGSet, unitPointedGSet]; by_cases h : x = k <;> simp [h]

private theorem projPointedGMap_spec (G : FinGroup) (n : Nat) (k y : Fin (trivPointedGSet G n).card) :
    (projPointedGMap G n k).toFun (some y) = if y = k then some ⟨0, Nat.zero_lt_one⟩ else none := rfl

private theorem proj2Map_spec (G : FinGroup) (k y : Fin (twoPointedGSet G).card) :
    (proj2Map G k).toFun (some y) = if y = k then some ⟨0, Nat.zero_lt_one⟩ else none := rfl

private def zeroToTwoMap (G : FinGroup) : PointedGMap (twoPointedGSet G) (zeroPointedGSet G) where
  toFun _ := none
  map_none := rfl
  map_act _ _ := rfl

private def unitToZeroMap (G : FinGroup) : PointedGMap (unitPointedGSet G) (zeroPointedGSet G) where
  toFun _ := none
  map_none := rfl
  map_act _ _ := rfl

private def finSum {G : FinGroup} (M : CommGMonoid G) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum M (fun k => f k.succ))

private theorem finSum_zero {G : FinGroup} (M : CommGMonoid G) (n : Nat) :
    finSum M (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, M.add_zero]

private theorem finSum_add {G : FinGroup} (M : CommGMonoid G) {n : Nat}
    (f g : Fin n → M.Carrier) :
    finSum M (fun k => M.add (f k) (g k)) = M.add (finSum M f) (finSum M g) := by
  induction n with
  | zero => exact (M.add_zero M.zero).symm
  | succ k ih =>
    simp only [finSum, ih]
    calc M.add (M.add (f ⟨0, _⟩) (g ⟨0, _⟩)) (M.add (finSum M (fun j => f j.succ)) (finSum M (fun j => g j.succ)))
        = M.add (f ⟨0, _⟩) (M.add (g ⟨0, _⟩) (M.add (finSum M (fun j => f j.succ)) (finSum M (fun j => g j.succ)))) :=
          M.add_assoc _ _ _
      _ = M.add (f ⟨0, _⟩) (M.add (finSum M (fun j => f j.succ)) (M.add (g ⟨0, _⟩) (finSum M (fun j => g j.succ)))) := by
          rw [← M.add_assoc (g ⟨0, _⟩), M.add_comm (g ⟨0, _⟩), M.add_assoc]
      _ = M.add (M.add (f ⟨0, _⟩) (finSum M (fun j => f j.succ))) (M.add (g ⟨0, _⟩) (finSum M (fun j => g j.succ))) :=
          (M.add_assoc _ _ _).symm

private theorem finSum_act {G : FinGroup} (M : CommGMonoid G) (g : G.Carrier) {n : Nat}
    (f : Fin n → M.Carrier) :
    M.act g (finSum M f) = finSum M (fun k => M.act g (f k)) := by
  induction n with
  | zero => exact M.act_zero g
  | succ k ih => simp only [finSum, M.act_add, ih]

private theorem finSum_single {G : FinGroup} (M : CommGMonoid G) {n : Nat}
    (k : Fin n) (x : M.Carrier) :
    finSum M (fun j : Fin n => if j = k then x else M.zero) = x := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [finSum, ↓reduceIte]
      have hz : (fun j : Fin m => if j.succ = (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) then x else M.zero) =
          fun _ => M.zero := by
        funext j; have hne : j.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) :=
          fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [if_neg hne]
      rw [hz, finSum_zero, M.add_zero]
    | succ k' =>
      simp only [finSum]
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨k' + 1, hkv⟩ :=
        fun h => Nat.noConfusion (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, M.zero_add]
      have heq : (fun j : Fin m => if j.succ = (⟨k' + 1, hkv⟩ : Fin (m + 1)) then x else M.zero) =
          (fun j : Fin m => if j = ⟨k', by omega⟩ then x else M.zero) := by
        funext j
        by_cases h : j = ⟨k', by omega⟩
        · subst h; simp [Fin.succ]
        · have h' : j.succ ≠ ⟨k' + 1, hkv⟩ := fun hh =>
            h (Fin.ext (Nat.succ.inj (congrArg Fin.val hh)))
          rw [if_neg h, if_neg h']
      rw [heq, ih ⟨k', by omega⟩]

private theorem finSum_swap {G : FinGroup} (M : CommGMonoid G) {m n : Nat}
    (f : Fin m → Fin n → M.Carrier) :
    finSum M (fun i => finSum M (fun j => f i j)) =
      finSum M (fun j => finSum M (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero M n).symm
  | succ k ih =>
    simp only [finSum, ih, finSum_add]

private theorem finSum_bijection {G : FinGroup} (M : CommGMonoid G) {n : Nat}
    (e eInv : Fin n → Fin n) (hl : ∀ x, eInv (e x) = x) (hr : ∀ y, e (eInv y) = y)
    (f : Fin n → M.Carrier) :
    finSum M (fun k => f (e k)) = finSum M f := by
  have h1 : finSum M (fun k => f (e k)) =
      finSum M (fun k => finSum M (fun j => if e k = j then f j else M.zero)) := by
    congr 1; funext k
    have : (fun j => if e k = j then f j else M.zero) = (fun j => if j = e k then f (e k) else M.zero) := by
      funext j; by_cases h : j = e k
      · subst h; simp
      · have h' : e k ≠ j := fun hh => h hh.symm
        simp [h, h']
    rw [this, finSum_single]
  rw [h1, finSum_swap]
  congr 1; funext j
  have : (fun k => if e k = j then f j else M.zero) = (fun k => if k = eInv j then f j else M.zero) := by
    funext k; by_cases h : k = eInv j
    · subst h; simp [hr]
    · have h' : e k ≠ j := fun hh => h (by rw [← hl k, hh])
      simp [h, h']
  rw [this, finSum_single]

private def gammaOfMonoid {G : FinGroup} (M : CommGMonoid G) : SpecialGammaGSpace G where
  obj T := {
    Carrier := Fin T.card → M.Carrier
    act := fun g v k => M.act g (v (T.act (G.inv g) k))
    act_one := fun v => by
      funext k
      have hinv : G.inv G.one = G.one := by
        calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
          _ = G.one := G.mul_left_inv G.one
      rw [hinv, T.act_one, M.act_one]
    act_mul := fun g h v => by
      funext k
      have hinv : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
        have h1 : G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h) = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc (G.inv g) g h, G.mul_left_inv, G.one_mul, G.mul_left_inv]
        calc G.inv (G.mul g h) = G.mul G.one (G.inv (G.mul g h)) := (G.one_mul _).symm
          _ = G.mul (G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h)) (G.inv (G.mul g h)) := by rw [h1]
          _ = G.mul (G.mul (G.inv h) (G.inv g)) (G.mul (G.mul g h) (G.inv (G.mul g h))) := G.mul_assoc _ _ _
          _ = G.mul (G.inv h) (G.inv g) := by rw [G.mul_right_inv, G.mul_one]
      rw [hinv, T.act_mul, M.act_mul]
  }
  map {S T} f v k := finSum M (fun j : Fin S.card => if f.toFun (some j) = some k then v j else M.zero)
  map_id {S} v := by
    funext k
    have : (fun j : Fin S.card => if (PointedGMap.id S).toFun (some j) = some k then v j else M.zero) =
        (fun j : Fin S.card => if j = k then v k else M.zero) := by
      funext j; simp only [PointedGMap.id]
      by_cases h : j = k
      · subst h; simp
      · have h' : some j ≠ some k := fun hh => h (Option.some.inj hh)
        simp [h, h']
    rw [this, finSum_single]
  map_comp {R S T} f e v := by
    funext k
    dsimp only [PointedGMap.comp]
    have h1 : finSum M (fun j : Fin S.card =>
        if f.toFun (some j) = some k then
          finSum M (fun i : Fin R.card => if e.toFun (some i) = some j then v i else M.zero)
        else M.zero) =
        finSum M (fun j : Fin S.card =>
          finSum M (fun i : Fin R.card =>
            if f.toFun (some j) = some k then
              (if e.toFun (some i) = some j then v i else M.zero)
            else M.zero)) := by
      congr 1; funext j; split
      · rfl
      · exact (finSum_zero M R.card).symm
    rw [h1, finSum_swap]
    congr 1; funext i
    have hopt : ∀ opt : Option (Fin S.card),
        (if f.toFun opt = some k then v i else M.zero) =
        finSum M (fun j : Fin S.card =>
          if f.toFun (some j) = some k then (if opt = some j then v i else M.zero) else M.zero) := by
      intro opt
      cases opt with
      | none =>
        simp only [f.map_none]
        have hz : (fun j : Fin S.card => if f.toFun (some j) = some k then
            (if (none : Option (Fin S.card)) = some j then v i else M.zero) else M.zero) = fun _ => M.zero := by
          funext j; split <;> simp
        rw [hz, finSum_zero]
        split
        · rename_i h; cases h
        · rfl
      | some j₀ =>
        by_cases hfj : f.toFun (some j₀) = some k
        · simp only [hfj, ↓reduceIte]
          have : (fun j : Fin S.card => if f.toFun (some j) = some k then
              (if some j₀ = some j then v i else M.zero) else M.zero) =
              (fun j : Fin S.card => if j = j₀ then v i else M.zero) := by
            funext j; by_cases h : j = j₀
            · subst h; simp [hfj]
            · have h' : some j₀ ≠ some j := fun hh => h (Option.some.inj hh).symm
              split <;> simp [h, h']
          rw [this, finSum_single]
        · simp only [hfj, ↓reduceIte]
          have hz : (fun j : Fin S.card => if f.toFun (some j) = some k then
              (if some j₀ = some j then v i else M.zero) else M.zero) = fun _ => M.zero := by
            funext j; by_cases h : j = j₀
            · subst h; simp [hfj]
            · have h' : some j₀ ≠ some j := fun hh => h (Option.some.inj hh).symm
              split <;> simp [h']
          rw [hz, finSum_zero]
    exact hopt (e.toFun (some i))
  map_act {S T} f g v := by
    funext k
    dsimp only
    rw [finSum_act]
    have hact : (fun k_1 => M.act g (if f.toFun (some k_1) = some (T.act (G.inv g) k) then v k_1 else M.zero)) =
        (fun k_1 => if f.toFun (some k_1) = some (T.act (G.inv g) k) then M.act g (v k_1) else M.zero) := by
      funext k_1; split
      · rfl
      · exact M.act_zero g
    rw [hact]
    have hbij := finSum_bijection M (S.act (G.inv g)) (S.act g)
      (fun x => by rw [← S.act_mul, G.mul_right_inv, S.act_one])
      (fun y => by rw [← S.act_mul, G.mul_left_inv, S.act_one])
      (fun j => if f.toFun (some j) = some (T.act (G.inv g) k) then M.act g (v j) else M.zero)
    rw [← hbij]
    congr 1; funext j
    have hiff : f.toFun (some j) = some k ↔ f.toFun (some (S.act (G.inv g) j)) = some (T.act (G.inv g) k) := by
      rw [f.map_act]
      constructor
      · intro h; rw [h]; rfl
      · intro h
        cases hf : f.toFun (some j) with
        | none => rw [hf] at h; simp only [Option.map_none] at h; cases h
        | some y =>
          rw [hf] at h
          have hy := Option.some.inj h
          have hy' : y = k := by
            calc y = T.act G.one y := (T.act_one y).symm
              _ = T.act (G.mul g (G.inv g)) y := by rw [G.mul_right_inv]
              _ = T.act g (T.act (G.inv g) y) := T.act_mul _ _ _
              _ = T.act g (T.act (G.inv g) k) := by rw [hy]
              _ = T.act (G.mul g (G.inv g)) k := (T.act_mul _ _ _).symm
              _ = k := by rw [G.mul_right_inv, T.act_one]
          rw [hy']
    by_cases h : f.toFun (some j) = some k
    · simp only [h, hiff.mp h, ↓reduceIte]
    · have h' : ¬ (f.toFun (some (S.act (G.inv g) j)) = some (T.act (G.inv g) k)) := fun hh => h (hiff.mpr hh)
      simp only [h, h', ↓reduceIte]
  segal T v k _ := v k
  segalInv T w k := w k ⟨0, Nat.zero_lt_one⟩
  segal_left_inv T v := rfl
  segal_right_inv T w := by
    funext k i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
  segal_act T g v k := by
    funext i; rfl
  segal_char T k p hp v := by
    funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    have : (fun j : Fin T.card => if p.toFun (some j) = some ⟨0, Nat.zero_lt_one⟩ then v j else M.zero) =
        (fun j : Fin T.card => if j = k then v k else M.zero) := by
      funext j; rw [hp j]
      by_cases h : j = k
      · subst h; simp
      · simp [h]
    rw [this, finSum_single]

private theorem fin2_cases {G : FinGroup} (k : Fin (twoPointedGSet G).card) :
    k = ⟨0, Nat.zero_lt_two⟩ ∨ k = ⟨1, Nat.one_lt_two⟩ := by
  rcases k with ⟨kv, hkv⟩
  dsimp only [twoPointedGSet] at hkv
  cases kv with
  | zero => exact Or.inl rfl
  | succ k' =>
    have : k' = 0 := by omega
    subst this; exact Or.inr rfl

private def f3_0 {G : FinGroup} : Fin (trivPointedGSet G 3).card := ⟨0, Nat.zero_lt_succ 2⟩
private def f3_1 {G : FinGroup} : Fin (trivPointedGSet G 3).card := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def f3_2 {G : FinGroup} : Fin (trivPointedGSet G 3).card := ⟨2, Nat.lt_succ_self 2⟩

private theorem fin3_cases {G : FinGroup} (k : Fin (trivPointedGSet G 3).card) :
    k = f3_0 ∨ k = f3_1 ∨ k = f3_2 := by
  rcases k with ⟨kv, hkv⟩
  dsimp only [trivPointedGSet] at hkv
  cases kv with
  | zero => exact Or.inl rfl
  | succ k' =>
    cases k' with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k'' =>
      have : k'' = 0 := by omega
      subst this; exact Or.inr (Or.inr rfl)

private theorem part3 (G : FinGroup) :
    (∀ F : SpecialGammaGSpace G,
      (∀ a b c, gammaAdd F (gammaAdd F a b) c = gammaAdd F a (gammaAdd F b c)) ∧
      (∀ a, gammaAdd F (gammaZero F) a = a) ∧
      (∀ a, gammaAdd F a (gammaZero F) = a) ∧
      (∀ a b, gammaAdd F a b = gammaAdd F b a) ∧
      (∀ g, (F.obj (unitPointedGSet G)).act g (gammaZero F) = gammaZero F) ∧
      (∀ g a b, (F.obj (unitPointedGSet G)).act g (gammaAdd F a b) =
        gammaAdd F ((F.obj (unitPointedGSet G)).act g a) ((F.obj (unitPointedGSet G)).act g b))) ∧
    (∀ M : CommGMonoid G,
      ∃ F : SpecialGammaGSpace G,
        ∃ (toF : M.Carrier → (F.obj (unitPointedGSet G)).Carrier)
          (invF : (F.obj (unitPointedGSet G)).Carrier → M.Carrier),
          (∀ a, invF (toF a) = a) ∧
          (∀ b, toF (invF b) = b) ∧
          toF M.zero = gammaZero F ∧
          (∀ a b, toF (M.add a b) = gammaAdd F (toF a) (toF b)) ∧
          (∀ g a, toF (M.act g a) = (F.obj (unitPointedGSet G)).act g (toF a))) := by
  constructor
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- add_assoc
      intro a b c
      let v3 : Fin 3 → (F.obj (unitPointedGSet G)).Carrier :=
        fun k => if k.val = 0 then a else if k.val = 1 then b else c
      let x3 := F.segalInv (trivPointedGSet G 3) v3
      have hx3 : ∀ k, F.segal (trivPointedGSet G 3) x3 k = v3 k :=
        fun k => congrFun (F.segal_right_inv (trivPointedGSet G 3) v3) k
      have hL : F.map (foldLeft3 G) x3 =
          F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then gammaAdd F a b else c) := by
        rw [← F.segal_left_inv (twoPointedGSet G) (F.map (foldLeft3 G) x3)]
        congr 1; funext k
        rw [F.segal_char (twoPointedGSet G) k (proj2Map G k) (proj2Map_spec G k), ← F.map_comp]
        rcases fin2_cases k with rfl | rfl
        · let i01 : PointedGMap (trivPointedGSet G 3) (twoPointedGSet G) := {
            toFun := fun x => match x with
              | none => none
              | some y => if y.val = 0 then some ⟨0, Nat.zero_lt_two⟩ else if y.val = 1 then some ⟨1, Nat.one_lt_two⟩ else none
            map_none := rfl
            map_act := fun _ x => by
              dsimp only [trivPointedGSet, twoPointedGSet]
              by_cases h0 : x.val = 0 <;> by_cases h1 : x.val = 1 <;> simp [h0, h1]
          }
          have hi01 : F.map i01 x3 = F.segalInv (twoPointedGSet G) (fun j => if j.val = 0 then a else b) := by
            rw [← F.segal_left_inv (twoPointedGSet G) (F.map i01 x3)]
            congr 1; funext j
            rw [F.segal_char (twoPointedGSet G) j (proj2Map G j) (proj2Map_spec G j), ← F.map_comp]
            rcases fin2_cases j with rfl | rfl
            · have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) i01 = projPointedGMap G 3 f3_0 := by
                apply pointedGMap_ext; rintro (_ | y); · rfl
                rcases fin3_cases y with rfl | rfl | rfl <;> rfl
              rw [hc, ← F.segal_char (trivPointedGSet G 3) f3_0 (projPointedGMap G 3 f3_0) (projPointedGMap_spec G 3 f3_0), hx3]; rfl
            · have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) i01 = projPointedGMap G 3 f3_1 := by
                apply pointedGMap_ext; rintro (_ | y); · rfl
                rcases fin3_cases y with rfl | rfl | rfl <;> rfl
              rw [hc, ← F.segal_char (trivPointedGSet G 3) f3_1 (projPointedGMap G 3 f3_1) (projPointedGMap_spec G 3 f3_1), hx3]; rfl
          have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) (foldLeft3 G) = PointedGMap.comp (fold2Map G) i01 := by
            apply pointedGMap_ext; rintro (_ | y); · rfl
            rcases fin3_cases y with rfl | rfl | rfl <;> rfl
          rw [hc, F.map_comp, hi01]; rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) (foldLeft3 G) = projPointedGMap G 3 f3_2 := by
            apply pointedGMap_ext; rintro (_ | y); · rfl
            rcases fin3_cases y with rfl | rfl | rfl <;> rfl
          rw [hc, ← F.segal_char (trivPointedGSet G 3) f3_2 (projPointedGMap G 3 f3_2) (projPointedGMap_spec G 3 f3_2), hx3]; rfl
      have hR : F.map (foldRight3 G) x3 =
          F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else gammaAdd F b c) := by
        rw [← F.segal_left_inv (twoPointedGSet G) (F.map (foldRight3 G) x3)]
        congr 1; funext k
        rw [F.segal_char (twoPointedGSet G) k (proj2Map G k) (proj2Map_spec G k), ← F.map_comp]
        rcases fin2_cases k with rfl | rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) (foldRight3 G) = projPointedGMap G 3 f3_0 := by
            apply pointedGMap_ext; rintro (_ | y); · rfl
            rcases fin3_cases y with rfl | rfl | rfl <;> rfl
          rw [hc, ← F.segal_char (trivPointedGSet G 3) f3_0 (projPointedGMap G 3 f3_0) (projPointedGMap_spec G 3 f3_0), hx3]; rfl
        · let i12 : PointedGMap (trivPointedGSet G 3) (twoPointedGSet G) := {
            toFun := fun x => match x with
              | none => none
              | some y => if y.val = 1 then some ⟨0, Nat.zero_lt_two⟩ else if y.val = 2 then some ⟨1, Nat.one_lt_two⟩ else none
            map_none := rfl
            map_act := fun _ x => by
              dsimp only [trivPointedGSet, twoPointedGSet]
              by_cases h1 : x.val = 1 <;> by_cases h2 : x.val = 2 <;> simp [h1, h2]
          }
          have hi12 : F.map i12 x3 = F.segalInv (twoPointedGSet G) (fun j => if j.val = 0 then b else c) := by
            rw [← F.segal_left_inv (twoPointedGSet G) (F.map i12 x3)]
            congr 1; funext j
            rw [F.segal_char (twoPointedGSet G) j (proj2Map G j) (proj2Map_spec G j), ← F.map_comp]
            rcases fin2_cases j with rfl | rfl
            · have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) i12 = projPointedGMap G 3 f3_1 := by
                apply pointedGMap_ext; rintro (_ | y); · rfl
                rcases fin3_cases y with rfl | rfl | rfl <;> rfl
              rw [hc, ← F.segal_char (trivPointedGSet G 3) f3_1 (projPointedGMap G 3 f3_1) (projPointedGMap_spec G 3 f3_1), hx3]; rfl
            · have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) i12 = projPointedGMap G 3 f3_2 := by
                apply pointedGMap_ext; rintro (_ | y); · rfl
                rcases fin3_cases y with rfl | rfl | rfl <;> rfl
              rw [hc, ← F.segal_char (trivPointedGSet G 3) f3_2 (projPointedGMap G 3 f3_2) (projPointedGMap_spec G 3 f3_2), hx3]; rfl
          have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) (foldRight3 G) = PointedGMap.comp (fold2Map G) i12 := by
            apply pointedGMap_ext; rintro (_ | y); · rfl
            rcases fin3_cases y with rfl | rfl | rfl <;> rfl
          rw [hc, F.map_comp, hi12]; rfl
      change F.map (fold2Map G) (F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then gammaAdd F a b else c)) =
        F.map (fold2Map G) (F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else gammaAdd F b c))
      rw [← hL, ← hR, ← F.map_comp, ← F.map_comp]
      congr 1
      apply pointedGMap_ext; rintro (_ | y); · rfl
      rcases fin3_cases y with rfl | rfl | rfl <;> rfl
    · -- zero_add
      intro a
      have hinr : F.map (inr2Map G) a = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then gammaZero F else a) := by
        rw [← F.segal_left_inv (twoPointedGSet G) (F.map (inr2Map G) a)]
        congr 1; funext k
        rw [F.segal_char (twoPointedGSet G) k (proj2Map G k) (proj2Map_spec G k), ← F.map_comp]
        rcases fin2_cases k with rfl | rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) (inr2Map G) =
              PointedGMap.comp (zeroToOneMap G) (unitToZeroMap G) := by
            apply pointedGMap_ext; intro x; cases x <;> rfl
          rw [hc, F.map_comp]
          have hz : F.map (unitToZeroMap G) a = F.segalInv (zeroPointedGSet G) Fin.elim0 := by
            rw [← F.segal_left_inv (zeroPointedGSet G) (F.map (unitToZeroMap G) a)]
            congr 1; funext i; exact Fin.elim0 i
          rw [hz]; rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) (inr2Map G) = PointedGMap.id (unitPointedGSet G) := by
            apply pointedGMap_ext; intro x; cases x with
            | none => rfl
            | some y => rcases y with ⟨yv, hyv⟩; have : yv = 0 := Nat.lt_one_iff.mp hyv; subst this; rfl
          rw [hc, F.map_id]; rfl
      dsimp only [gammaAdd]
      rw [← hinr, ← F.map_comp]
      have hc : PointedGMap.comp (fold2Map G) (inr2Map G) = PointedGMap.id (unitPointedGSet G) := by
        apply pointedGMap_ext; intro x; cases x with
        | none => rfl
        | some y => rcases y with ⟨yv, hyv⟩; have : yv = 0 := Nat.lt_one_iff.mp hyv; subst this; rfl
      rw [hc, F.map_id]
    · -- add_zero
      intro a
      have hinl : F.map (inl2Map G) a = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else gammaZero F) := by
        rw [← F.segal_left_inv (twoPointedGSet G) (F.map (inl2Map G) a)]
        congr 1; funext k
        rw [F.segal_char (twoPointedGSet G) k (proj2Map G k) (proj2Map_spec G k), ← F.map_comp]
        rcases fin2_cases k with rfl | rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) (inl2Map G) = PointedGMap.id (unitPointedGSet G) := by
            apply pointedGMap_ext; intro x; cases x with
            | none => rfl
            | some y => rcases y with ⟨yv, hyv⟩; have : yv = 0 := Nat.lt_one_iff.mp hyv; subst this; rfl
          rw [hc, F.map_id]; rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) (inl2Map G) =
              PointedGMap.comp (zeroToOneMap G) (unitToZeroMap G) := by
            apply pointedGMap_ext; intro x; cases x <;> rfl
          rw [hc, F.map_comp]
          have hz : F.map (unitToZeroMap G) a = F.segalInv (zeroPointedGSet G) Fin.elim0 := by
            rw [← F.segal_left_inv (zeroPointedGSet G) (F.map (unitToZeroMap G) a)]
            congr 1; funext i; exact Fin.elim0 i
          rw [hz]; rfl
      dsimp only [gammaAdd]
      rw [← hinl, ← F.map_comp]
      have hc : PointedGMap.comp (fold2Map G) (inl2Map G) = PointedGMap.id (unitPointedGSet G) := by
        apply pointedGMap_ext; intro x; cases x with
        | none => rfl
        | some y => rcases y with ⟨yv, hyv⟩; have : yv = 0 := Nat.lt_one_iff.mp hyv; subst this; rfl
      rw [hc, F.map_id]
    · -- add_comm
      intro a b
      let x2 := F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else b)
      have hsw : F.map (swap2Map G) x2 = F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then b else a) := by
        rw [← F.segal_left_inv (twoPointedGSet G) (F.map (swap2Map G) x2)]
        congr 1; funext k
        rw [F.segal_char (twoPointedGSet G) k (proj2Map G k) (proj2Map_spec G k), ← F.map_comp]
        rcases fin2_cases k with rfl | rfl
        · have hc : PointedGMap.comp (proj2Map G ⟨0, Nat.zero_lt_two⟩) (swap2Map G) = proj2Map G ⟨1, Nat.one_lt_two⟩ := by
            apply pointedGMap_ext; rintro (_ | y); · rfl
            rcases fin2_cases y with rfl | rfl <;> rfl
          rw [hc, ← F.segal_char (twoPointedGSet G) ⟨1, Nat.one_lt_two⟩ (proj2Map G ⟨1, Nat.one_lt_two⟩) (proj2Map_spec G ⟨1, Nat.one_lt_two⟩)]
          exact congrFun (F.segal_right_inv (twoPointedGSet G) _) ⟨1, Nat.one_lt_two⟩
        · have hc : PointedGMap.comp (proj2Map G ⟨1, Nat.one_lt_two⟩) (swap2Map G) = proj2Map G ⟨0, Nat.zero_lt_two⟩ := by
            apply pointedGMap_ext; rintro (_ | y); · rfl
            rcases fin2_cases y with rfl | rfl <;> rfl
          rw [hc, ← F.segal_char (twoPointedGSet G) ⟨0, Nat.zero_lt_two⟩ (proj2Map G ⟨0, Nat.zero_lt_two⟩) (proj2Map_spec G ⟨0, Nat.zero_lt_two⟩)]
          exact congrFun (F.segal_right_inv (twoPointedGSet G) _) ⟨0, Nat.zero_lt_two⟩
      dsimp only [gammaAdd]
      rw [← hsw, ← F.map_comp]
      have hc : PointedGMap.comp (fold2Map G) (swap2Map G) = fold2Map G := by
        apply pointedGMap_ext; rintro (_ | y); · rfl
        rcases fin2_cases y with rfl | rfl <;> rfl
      rw [hc]
    · -- act_zero
      intro g
      dsimp only [gammaZero]
      rw [← F.map_act]
      congr 1
      rw [← F.segal_left_inv (zeroPointedGSet G) ((F.obj (zeroPointedGSet G)).act g _)]
      congr 1; funext i; exact Fin.elim0 i
    · -- act_add
      intro g a b
      dsimp only [gammaAdd]
      rw [← F.map_act]
      congr 1
      rw [← F.segal_left_inv (twoPointedGSet G) ((F.obj (twoPointedGSet G)).act g _)]
      congr 1; funext k
      rw [F.segal_act, F.segal_right_inv]
      dsimp only [twoPointedGSet]
      by_cases h : k.val = 0 <;> simp [h]
  · intro M
    refine ⟨gammaOfMonoid M, fun a _ => a, fun v => v ⟨0, Nat.zero_lt_one⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro v; funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]
    · funext k; rfl
    · intro a b; funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      subst hk
      simp only [gammaAdd, gammaOfMonoid, fold2Map, twoPointedGSet, ↓reduceIte, finSum, M.add_zero]
      rfl
    · intro g a; funext k; rfl

end OMA_mo_369984

theorem OMA.solution : type_of% @OMA.S_mo_369984.main :=
  ⟨OMA_mo_369984.part1A, OMA_mo_369984.part1B, OMA_mo_369984.part1C,
   OMA_mo_369984.part2A, OMA_mo_369984.part2B, OMA_mo_369984.part3⟩
