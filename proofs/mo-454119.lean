import OMAStatements.S_mo_454119

namespace OMA.P_mo_454119

open OMA.S_mo_454119

/-! ## Section 1: Field, kSum, and finite-dimensional linear algebra -/

private lemma k_add_zero (K : FieldS) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma k_neg_add_cancel (K : FieldS) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

private lemma k_mul_one (K : FieldS) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma k_right_distrib (K : FieldS) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma k_add_left_cancel (K : FieldS) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, k_neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

private lemma k_mul_zero (K : FieldS) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, k_add_zero]
  exact k_add_left_cancel K h

private lemma k_zero_mul (K : FieldS) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private lemma k_neg_unique (K : FieldS) {a b : K.Carrier} (h : K.add a b = K.zero) :
    b = K.neg a := by
  have h1 : K.add a b = K.add a (K.neg a) := by rw [h, K.add_neg_cancel]
  exact k_add_left_cancel K h1

private lemma k_neg_zero (K : FieldS) : K.neg K.zero = K.zero :=
  (k_neg_unique K (K.zero_add K.zero)).symm

private lemma k_neg_neg (K : FieldS) (a : K.Carrier) : K.neg (K.neg a) = a :=
  (k_neg_unique K (k_neg_add_cancel K a)).symm

private lemma k_neg_add (K : FieldS) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm; apply k_neg_unique K
  calc K.add (K.add a b) (K.add (K.neg a) (K.neg b))
      = K.add (K.add a (K.neg a)) (K.add b (K.neg b)) := by
        rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc (K.neg a), ← K.add_assoc]
    _ = K.zero := by rw [K.add_neg_cancel, K.add_neg_cancel, K.zero_add]

private lemma k_mul_neg (K : FieldS) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_neg_unique K
  rw [← K.left_distrib, K.add_neg_cancel, k_mul_zero]

private lemma k_neg_mul (K : FieldS) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private lemma k_neg_mul_neg (K : FieldS) (a b : K.Carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [k_neg_mul, k_mul_neg, k_neg_neg]

private lemma k_inv_mul_cancel (K : FieldS) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private lemma k_mul_ne_zero (K : FieldS) {a b : K.Carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  have h1 : K.mul (K.inv a) (K.mul a b) = K.zero := by rw [h, k_mul_zero]
  rw [← K.mul_assoc, k_inv_mul_cancel K ha, K.one_mul] at h1
  exact hb h1

private lemma k_sub_eq_zero_iff (K : FieldS) (a b : K.Carrier) :
    K.add a (K.neg b) = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => K.add x b) h
    rw [K.add_assoc, k_neg_add_cancel, k_add_zero, K.zero_add] at h1
    exact h1
  · intro h; rw [h, K.add_neg_cancel]

private lemma kSum_congr (K : FieldS) {n : Nat} {f g : Fin n → K.Carrier}
    (h : ∀ i, f i = g i) : kSum K f = kSum K g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [kSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma kSum_zero (K : FieldS) {n : Nat} : kSum K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [kSum, ih, K.zero_add]

private lemma kSum_add (K : FieldS) {n : Nat} (f g : Fin n → K.Carrier) :
    kSum K (fun i => K.add (f i) (g i)) = K.add (kSum K f) (kSum K g) := by
  induction n with
  | zero => simp only [kSum, K.zero_add]
  | succ m ih =>
    simp only [kSum, ih]
    rw [K.add_assoc, ← K.add_assoc (kSum K (fun i => g i.castSucc)),
        K.add_comm (kSum K (fun i => g i.castSucc)) (f (Fin.last m)),
        K.add_assoc (f (Fin.last m)), ← K.add_assoc]

private lemma kSum_neg (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) :
    kSum K (fun i => K.neg (f i)) = K.neg (kSum K f) := by
  induction n with
  | zero => simp only [kSum, k_neg_zero]
  | succ m ih => simp only [kSum, ih, k_neg_add]

private lemma kSum_mul_left (K : FieldS) {n : Nat} (c : K.Carrier) (f : Fin n → K.Carrier) :
    kSum K (fun i => K.mul c (f i)) = K.mul c (kSum K f) := by
  induction n with
  | zero => simp only [kSum, k_mul_zero]
  | succ m ih => simp only [kSum, ih, K.left_distrib]

private lemma kSum_mul_right (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) (c : K.Carrier) :
    kSum K (fun i => K.mul (f i) c) = K.mul (kSum K f) c := by
  induction n with
  | zero => simp only [kSum, k_zero_mul]
  | succ m ih => simp only [kSum, ih, k_right_distrib]

private lemma kSum_comm (K : FieldS) {m n : Nat} (f : Fin m → Fin n → K.Carrier) :
    kSum K (fun i => kSum K (fun j => f i j)) = kSum K (fun j => kSum K (fun i => f i j)) := by
  induction m with
  | zero => simp only [kSum, kSum_zero]
  | succ r ih => simp only [kSum, ih, kSum_add]

private lemma kSum_single (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) (i0 : Fin n)
    (h : ∀ i, i ≠ i0 → f i = K.zero) : kSum K f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [kSum]
    by_cases hlast : i0 = Fin.last m
    · subst hlast
      have hz : kSum K (fun i : Fin m => f i.castSucc) = K.zero := by
        rw [kSum_congr K (g := fun _ => K.zero) (fun i => h i.castSucc (fun hc => by have := i.isLt; have hv : i.val = m := congrArg Fin.val hc; omega))]
        exact kSum_zero K
      rw [hz, K.zero_add]
    · have hlt : i0.val < m := by
        have := i0.isLt
        have hne : i0.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      let j0 : Fin m := ⟨i0.val, hlt⟩
      have hlast0 : f (Fin.last m) = K.zero := h (Fin.last m) (fun hc => hlast hc.symm)
      have hrec : kSum K (fun i : Fin m => f i.castSucc) = f j0.castSucc := by
        apply ih (fun i => f i.castSucc) j0
        intro i hi
        apply h i.castSucc
        intro hc
        have hv : i.castSucc.val = i0.val := congrArg Fin.val hc
        exact hi (Fin.ext hv)
      rw [hrec, hlast0, k_add_zero]
      rfl

/-! ### Vector helpers and finite-dimensional `lin_inj_surj` -/

private lemma vecAdd_zero (K : FieldS) {d : Nat} (u : Fin d → K.Carrier) :
    vecAdd K u (vecZero K d) = u := by
  funext i; exact k_add_zero K (u i)

private lemma vecAdd_assoc (K : FieldS) {d : Nat} (u v w : Fin d → K.Carrier) :
    vecAdd K (vecAdd K u v) w = vecAdd K u (vecAdd K v w) := by
  funext i; exact K.add_assoc (u i) (v i) (w i)

private lemma vecAdd_comm (K : FieldS) {d : Nat} (u v : Fin d → K.Carrier) :
    vecAdd K u v = vecAdd K v u := by
  funext i; exact K.add_comm (u i) (v i)

private lemma vecAdd_neg_cancel (K : FieldS) {d : Nat} (u : Fin d → K.Carrier) :
    vecAdd K u (vecNeg K u) = vecZero K d := by
  funext i; exact K.add_neg_cancel (u i)

private lemma vecSmul_zero (K : FieldS) {d : Nat} (c : K.Carrier) :
    vecSmul K c (vecZero K d) = vecZero K d := by
  funext i; exact k_mul_zero K c

private lemma vecZero_smul (K : FieldS) {d : Nat} (u : Fin d → K.Carrier) :
    vecSmul K K.zero u = vecZero K d := by
  funext i; exact k_zero_mul K (u i)

private lemma vecSmul_smul (K : FieldS) {d : Nat} (a b : K.Carrier) (u : Fin d → K.Carrier) :
    vecSmul K a (vecSmul K b u) = vecSmul K (K.mul a b) u := by
  funext i; exact (K.mul_assoc a b (u i)).symm

private lemma vecSmul_add (K : FieldS) {d : Nat} (c : K.Carrier) (u v : Fin d → K.Carrier) :
    vecSmul K c (vecAdd K u v) = vecAdd K (vecSmul K c u) (vecSmul K c v) := by
  funext i; exact K.left_distrib c (u i) (v i)

private lemma vecAdd_smul (K : FieldS) {d : Nat} (a b : K.Carrier) (u : Fin d → K.Carrier) :
    vecSmul K (K.add a b) u = vecAdd K (vecSmul K a u) (vecSmul K b u) := by
  funext i; exact k_right_distrib K a b (u i)

private lemma vecNeg_eq_smul (K : FieldS) {d : Nat} (u : Fin d → K.Carrier) :
    vecNeg K u = vecSmul K (K.neg K.one) u := by
  funext i; simp only [vecNeg, vecSmul, k_neg_mul, K.one_mul]

private lemma vec_expand (K : FieldS) {d : Nat} (u : Fin d → K.Carrier) :
    u = linComb K (fun i => stdBasis K i) u := by
  funext k
  simp only [linComb, stdBasis]
  rw [kSum_single K _ k]
  · simp only [↓reduceIte, k_mul_one]
  · intro i hi
    have hne : k ≠ i := fun h => hi h.symm
    simp only [hne, ↓reduceIte, k_mul_zero]

private lemma alg_mul_zero_left (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x : Fin d → K.Carrier) : A.mul (vecZero K d) x = vecZero K d := by
  have h := A.mul_smul_left K.zero x x
  rw [vecZero_smul, vecZero_smul] at h
  exact h

private lemma alg_mul_zero_right (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x : Fin d → K.Carrier) : A.mul x (vecZero K d) = vecZero K d := by
  have h := A.mul_smul_right K.zero x x
  rw [vecZero_smul, vecZero_smul] at h
  exact h

private lemma alg_mul_neg_left (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x y : Fin d → K.Carrier) : A.mul (vecNeg K x) y = vecNeg K (A.mul x y) := by
  rw [vecNeg_eq_smul, A.mul_smul_left, ← vecNeg_eq_smul]

private lemma alg_mul_neg_right (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x y : Fin d → K.Carrier) : A.mul x (vecNeg K y) = vecNeg K (A.mul x y) := by
  rw [vecNeg_eq_smul, A.mul_smul_right, ← vecNeg_eq_smul]

private lemma alg_mul_linComb_left (K : FieldS) {r d : Nat} (A : FinDimAlg K d)
    (vs : Fin r → (Fin d → K.Carrier)) (c : Fin r → K.Carrier) (y : Fin d → K.Carrier) :
    A.mul (linComb K vs c) y = linComb K (fun i => A.mul (vs i) y) c := by
  induction r with
  | zero =>
    have h0 : linComb K vs c = vecZero K d := by funext k; rfl
    have h1 : linComb K (fun i => A.mul (vs i) y) c = vecZero K d := by funext k; rfl
    rw [h0, h1, alg_mul_zero_left]
  | succ m ih =>
    have hsplit : linComb K vs c =
        vecAdd K (linComb K (fun i : Fin m => vs i.castSucc) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last m)) (vs (Fin.last m))) := by
      funext k; rfl
    have hsplit2 : linComb K (fun i => A.mul (vs i) y) c =
        vecAdd K (linComb K (fun i : Fin m => A.mul (vs i.castSucc) y) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last m)) (A.mul (vs (Fin.last m)) y)) := by
      funext k; rfl
    rw [hsplit, hsplit2, A.mul_add_left, A.mul_smul_left, ih]

private lemma alg_mul_linComb_right (K : FieldS) {r d : Nat} (A : FinDimAlg K d)
    (x : Fin d → K.Carrier) (vs : Fin r → (Fin d → K.Carrier)) (c : Fin r → K.Carrier) :
    A.mul x (linComb K vs c) = linComb K (fun i => A.mul x (vs i)) c := by
  induction r with
  | zero =>
    have h0 : linComb K vs c = vecZero K d := by funext k; rfl
    have h1 : linComb K (fun i => A.mul x (vs i)) c = vecZero K d := by funext k; rfl
    rw [h0, h1, alg_mul_zero_right]
  | succ m ih =>
    have hsplit : linComb K vs c =
        vecAdd K (linComb K (fun i : Fin m => vs i.castSucc) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last m)) (vs (Fin.last m))) := by
      funext k; rfl
    have hsplit2 : linComb K (fun i => A.mul x (vs i)) c =
        vecAdd K (linComb K (fun i : Fin m => A.mul x (vs i.castSucc)) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last m)) (A.mul x (vs (Fin.last m)))) := by
      funext k; rfl
    rw [hsplit, hsplit2, A.mul_add_right, A.mul_smul_right, ih]

private lemma exists_nonzero_coord (K : FieldS) {n : Nat} {v : Fin n → K.Carrier}
    (hv : v ≠ vecZero K n) : ∃ k : Fin n, v k ≠ K.zero :=
  Classical.byContradiction (fun h => hv (funext fun k =>
    Classical.byContradiction (fun hne => h ⟨k, hne⟩)))

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping `k0`. -/
private def skipIdx {n : Nat} (k0 : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

/-- Drop coordinate `k0` from a vector in `K^(n+1)`. -/
private def dropCoord (K : FieldS) {n : Nat} (k0 : Fin (n + 1)) (v : Fin (n + 1) → K.Carrier) :
    Fin n → K.Carrier :=
  fun i => v (skipIdx k0 i)

private lemma eq_of_dropCoord_eq (K : FieldS) {n : Nat} (k0 : Fin (n + 1))
    {u v : Fin (n + 1) → K.Carrier}
    (hdrop : dropCoord K k0 u = dropCoord K k0 v) (hk0 : u k0 = v k0) : u = v := by
  funext j
  by_cases hj : j = k0
  · subst hj; exact hk0
  · have hne : j.val ≠ k0.val := fun h => hj (Fin.ext h)
    by_cases hlt : j.val < k0.val
    · have hjlt : j.val < n := by have := k0.isLt; omega
      let i : Fin n := ⟨j.val, hjlt⟩
      have hskip : skipIdx k0 i = j := by
        apply Fin.ext; simp only [skipIdx, i, hlt, ↓reduceDIte]
      have hi := congrFun hdrop i
      simp only [dropCoord, hskip] at hi
      exact hi
    · have hjpos : 0 < j.val := by omega
      have hjlt : j.val - 1 < n := by have := j.isLt; omega
      let i : Fin n := ⟨j.val - 1, hjlt⟩
      have hnotlt : ¬ i.val < k0.val := by simp only [i]; omega
      have hskip : skipIdx k0 i = j := by
        apply Fin.ext; simp only [skipIdx, i, hnotlt, ↓reduceDIte]; omega
      have hi := congrFun hdrop i
      simp only [dropCoord, hskip] at hi
      exact hi

/-- Append `0` at the last coordinate to embed `K^n → K^(n+1)`. -/
private def embedInit (K : FieldS) {n : Nat} (u : Fin n → K.Carrier) : Fin (n + 1) → K.Carrier :=
  fun j => if h : j.val < n then u ⟨j.val, h⟩ else K.zero

private lemma embedInit_add (K : FieldS) {n : Nat} (u v : Fin n → K.Carrier) :
    embedInit K (vecAdd K u v) = vecAdd K (embedInit K u) (embedInit K v) := by
  funext j; simp only [embedInit, vecAdd]
  by_cases h : j.val < n
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, K.zero_add]

private lemma embedInit_smul (K : FieldS) {n : Nat} (c : K.Carrier) (u : Fin n → K.Carrier) :
    embedInit K (vecSmul K c u) = vecSmul K c (embedInit K u) := by
  funext j; simp only [embedInit, vecSmul]
  by_cases h : j.val < n
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, k_mul_zero]

/-- Finite-dimensional rank-nullity: every injective `K`-linear endomorphism of `K^n`
    is surjective (proved by Gaussian elimination on `n`). -/
private lemma lin_inj_surj (K : FieldS) :
    ∀ (n : Nat) (L : (Fin n → K.Carrier) → (Fin n → K.Carrier)),
      (∀ u v, L (vecAdd K u v) = vecAdd K (L u) (L v)) →
      (∀ c u, L (vecSmul K c u) = vecSmul K c (L u)) →
      (∀ u, L u = vecZero K n → u = vecZero K n) →
      ∀ y, ∃ x, L x = y := by
  intro n
  induction n with
  | zero =>
    intro L _ _ _ y
    refine ⟨vecZero K 0, ?_⟩
    funext i; exact Fin.elim0 i
  | succ m ih =>
    intro L hAdd hSmul hInj y
    have hL0 : L (vecZero K (m + 1)) = vecZero K (m + 1) := by
      have h := hSmul K.zero (vecZero K (m + 1))
      rw [vecZero_smul, vecZero_smul] at h
      exact h
    let en : Fin (m + 1) → K.Carrier := stdBasis K (Fin.last m)
    have hen_ne : en ≠ vecZero K (m + 1) := by
      intro h
      have h1 := congrFun h (Fin.last m)
      simp only [en, stdBasis, vecZero, ↓reduceIte] at h1
      exact K.zero_ne_one h1.symm
    let v := L en
    have hv_ne : v ≠ vecZero K (m + 1) := fun h => hen_ne (hInj en h)
    obtain ⟨k0, hk0⟩ := exists_nonzero_coord K hv_ne
    let inv_vk0 := K.inv (v k0)
    let L' : (Fin m → K.Carrier) → (Fin m → K.Carrier) := fun u =>
      dropCoord K k0 (vecAdd K (L (embedInit K u))
        (vecSmul K (K.neg (K.mul (L (embedInit K u) k0) inv_vk0)) v))
    have hL'_add : ∀ u1 u2, L' (vecAdd K u1 u2) = vecAdd K (L' u1) (L' u2) := by
      intro u1 u2; funext i
      simp only [L', dropCoord, vecAdd, vecSmul, embedInit_add, hAdd]
      rw [k_right_distrib, k_neg_add, k_right_distrib]
      rw [K.add_assoc, ← K.add_assoc (L (embedInit K u2) (skipIdx k0 i)),
          K.add_comm (L (embedInit K u2) (skipIdx k0 i)),
          K.add_assoc, ← K.add_assoc]
    have hL'_smul : ∀ c u, L' (vecSmul K c u) = vecSmul K c (L' u) := by
      intro c u; funext i
      simp only [L', dropCoord, vecAdd, vecSmul, embedInit_smul, hSmul]
      rw [K.left_distrib, k_neg_mul, k_neg_mul, k_mul_neg, K.mul_assoc, K.mul_assoc, K.mul_assoc]
    have hL'_inj : ∀ u, L' u = vecZero K m → u = vecZero K m := by
      intro u hu
      let α := K.neg (K.mul (L (embedInit K u) k0) inv_vk0)
      let w := vecAdd K (embedInit K u) (vecSmul K α en)
      have hLw : L w = vecAdd K (L (embedInit K u)) (vecSmul K α v) := by
        simp only [w, v, hAdd, hSmul]
      have hLw_k0 : L w k0 = K.zero := by
        rw [hLw]
        simp only [vecAdd, vecSmul, α, inv_vk0]
        rw [k_neg_mul, K.mul_assoc, k_inv_mul_cancel K hk0, k_mul_one, K.add_neg_cancel]
      have hLw_zero : L w = vecZero K (m + 1) := by
        apply eq_of_dropCoord_eq K k0
        · rw [hLw]; exact hu
        · exact hLw_k0
      have hw_zero : w = vecZero K (m + 1) := hInj w hLw_zero
      funext i
      have hi := congrFun hw_zero i.castSucc
      have hlt : i.castSucc.val < m := i.isLt
      have hne : i.castSucc ≠ Fin.last m := fun hc => by
        have := i.isLt; have hv : i.val = m := congrArg Fin.val hc; omega
      simp only [w, vecAdd, vecSmul, embedInit, hlt, ↓reduceDIte, en, stdBasis, hne,
                 ↓reduceIte, k_mul_zero, k_add_zero, vecZero] at hi
      exact hi
    let β := K.mul (y k0) inv_vk0
    let y1 := vecAdd K y (vecSmul K (K.neg β) v)
    obtain ⟨u, hu⟩ := ih L' hL'_add hL'_smul hL'_inj (dropCoord K k0 y1)
    let α := K.neg (K.mul (L (embedInit K u) k0) inv_vk0)
    have heq_y1 : vecAdd K (L (embedInit K u)) (vecSmul K α v) = y1 := by
      apply eq_of_dropCoord_eq K k0
      · exact hu
      · simp only [vecAdd, vecSmul, α, y1, β, inv_vk0]
        rw [k_neg_mul, K.mul_assoc, k_inv_mul_cancel K hk0, k_mul_one, K.add_neg_cancel,
            k_neg_mul, K.mul_assoc, k_inv_mul_cancel K hk0, k_mul_one, K.add_neg_cancel]
    refine ⟨vecAdd K (embedInit K u) (vecSmul K (K.add α β) en), ?_⟩
    rw [hAdd, hSmul, vecAdd_smul, ← vecAdd_assoc]
    change vecAdd K (vecAdd K (L (embedInit K u)) (vecSmul K α v)) (vecSmul K β v) = y
    rw [heq_y1]
    simp only [y1, vecAdd_assoc, ← vecAdd_smul, k_neg_add_cancel, vecZero_smul, vecAdd_zero]

private lemma div_of_no_zero_divisors (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (hNZD : ∀ x y, x ≠ vecZero K d → y ≠ vecZero K d → A.mul x y ≠ vecZero K d) :
    IsDivision K d A := by
  intro x hx
  obtain ⟨y, hy⟩ := lin_inj_surj K d (fun z => A.mul x z)
    (fun u v => A.mul_add_right x u v)
    (fun c u => A.mul_smul_right c x u)
    (fun u hu => Classical.byContradiction (fun hne => hNZD x u hx hne hu))
    A.one
  obtain ⟨y', hy'⟩ := lin_inj_surj K d (fun z => A.mul z x)
    (fun u v => A.mul_add_left u v x)
    (fun c u => A.mul_smul_left c u x)
    (fun u hu => Classical.byContradiction (fun hne => hNZD u x hne hx hu))
    A.one
  have heq : y' = y := by
    calc y' = A.mul y' A.one := (A.mul_one y').symm
      _ = A.mul y' (A.mul x y) := by rw [hy]
      _ = A.mul (A.mul y' x) y := (A.mul_assoc y' x y).symm
      _ = A.mul A.one y := by rw [hy']
      _ = y := A.one_mul y
  exact ⟨y, hy, heq ▸ hy'⟩

/-! ## Section 2: Part 1 — Albert's 2-torsion theorem (`A ⊗_K A ≅ End_K(A)`) -/

private lemma sigma_zero (K : FieldS) {m : Nat} {A : FinDimAlg K ((2 * m) * (2 * m))}
    (S : SympInv K m A) : S.sigma (vecZero K _) = vecZero K _ := by
  have h := S.sigma_smul K.zero (vecZero K _)
  rw [vecZero_smul, vecZero_smul] at h
  exact h

private lemma sigma_one (K : FieldS) {m : Nat} {A : FinDimAlg K ((2 * m) * (2 * m))}
    (S : SympInv K m A) : S.sigma A.one = A.one := by
  calc S.sigma A.one = A.mul A.one (S.sigma A.one) := (A.one_mul _).symm
    _ = A.mul (S.sigma (S.sigma A.one)) (S.sigma A.one) := by rw [S.sigma_invol]
    _ = S.sigma (A.mul A.one (S.sigma A.one)) := (S.sigma_mul _ _).symm
    _ = S.sigma (S.sigma A.one) := by rw [A.one_mul]
    _ = A.one := S.sigma_invol A.one

private lemma sigma_linComb (K : FieldS) {m r : Nat} {A : FinDimAlg K ((2 * m) * (2 * m))}
    (S : SympInv K m A) (vs : Fin r → (Fin ((2 * m) * (2 * m)) → K.Carrier))
    (c : Fin r → K.Carrier) :
    S.sigma (linComb K vs c) = linComb K (fun i => S.sigma (vs i)) c := by
  induction r with
  | zero =>
    have h0 : linComb K vs c = vecZero K _ := by funext k; rfl
    have h1 : linComb K (fun i => S.sigma (vs i)) c = vecZero K _ := by funext k; rfl
    rw [h0, h1, sigma_zero]
  | succ p ih =>
    have h1 : linComb K vs c =
        vecAdd K (linComb K (fun i : Fin p => vs i.castSucc) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last p)) (vs (Fin.last p))) := by funext k; rfl
    have h2 : linComb K (fun i => S.sigma (vs i)) c =
        vecAdd K (linComb K (fun i : Fin p => S.sigma (vs i.castSucc)) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last p)) (S.sigma (vs (Fin.last p)))) := by funext k; rfl
    rw [h1, h2, S.sigma_add, S.sigma_smul, ih]

/-- The canonical `K`-algebra map `Φ : A ⊗_K A → End_K(A)`,
    `Φ(a ⊗ b)(x) = a · x · σ(b)`. -/
private def phiMap (K : FieldS) {m : Nat} (A : FinDimAlg K ((2 * m) * (2 * m)))
    (S : SympInv K m A)
    (T : Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier) :
    Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier :=
  fun k l =>
    kSum K (fun i =>
      kSum K (fun j =>
        K.mul (T i j)
          (A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j)) k)))

/-- Action of `Φ(T)` on any vector `x ∈ A` is `∑_i e_i · x · σ(T_i)`. -/
private lemma phiMap_apply (K : FieldS) {m : Nat} (A : FinDimAlg K ((2 * m) * (2 * m)))
    (S : SympInv K m A)
    (T : Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier)
    (x : Fin ((2 * m) * (2 * m)) → K.Carrier) :
    (fun k => kSum K (fun l => K.mul (phiMap K A S T k l) (x l))) =
      fun k => kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T i)) k) := by
  funext k
  have h1 : kSum K (fun l => K.mul (phiMap K A S T k l) (x l)) =
      kSum K (fun i =>
        kSum K (fun l =>
          K.mul (x l)
            (kSum K (fun j =>
              K.mul (T i j)
                (A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j)) k))))) := by
    simp only [phiMap]
    calc kSum K (fun l => K.mul (kSum K (fun i => kSum K (fun j =>
            K.mul (T i j) (A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j)) k)))) (x l))
        = kSum K (fun l => kSum K (fun i => K.mul (kSum K (fun j =>
            K.mul (T i j) (A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j)) k))) (x l))) := by
          apply kSum_congr K; intro l; rw [← kSum_mul_right]
      _ = kSum K (fun i => kSum K (fun l => K.mul (x l) (kSum K (fun j =>
            K.mul (T i j) (A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j)) k))))) := by
          rw [kSum_comm K]; apply kSum_congr K; intro i; apply kSum_congr K; intro l; rw [K.mul_comm]
  rw [h1]
  apply kSum_congr K; intro i
  have hTi : S.sigma (T i) = linComb K (fun j => S.sigma (stdBasis K j)) (T i) := by
    conv => lhs; rw [vec_expand K (T i)]
    exact sigma_linComb K S _ _
  have hx : x = linComb K (fun l => stdBasis K l) x := vec_expand K x
  have hmul : A.mul (A.mul (stdBasis K i) x) (S.sigma (T i)) =
      linComb K (fun l => linComb K (fun j =>
        A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j))) (T i)) x := by
    calc A.mul (A.mul (stdBasis K i) x) (S.sigma (T i))
        = A.mul (A.mul (stdBasis K i) (linComb K (fun l => stdBasis K l) x)) (S.sigma (T i)) := by rw [← hx]
      _ = A.mul (linComb K (fun l => A.mul (stdBasis K i) (stdBasis K l)) x) (S.sigma (T i)) := by
          rw [alg_mul_linComb_right]
      _ = linComb K (fun l => A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (T i))) x := by
          rw [alg_mul_linComb_left]
      _ = linComb K (fun l => linComb K (fun j =>
            A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (stdBasis K j))) (T i)) x := by
          congr 1; funext l
          rw [hTi, alg_mul_linComb_right]
  exact (congrFun hmul k).symm

/-- Helper counting nonzero rows among indices `< k`. -/
private noncomputable def nonzeroRowsGo (K : FieldS) {d : Nat}
    (T : Fin d → Fin d → K.Carrier) : (k : Nat) → k ≤ d → Nat
  | 0, _ => 0
  | k + 1, hk =>
    nonzeroRowsGo K T k (Nat.le_of_succ_le hk) +
    @ite _ (T ⟨k, hk⟩ = vecZero K d) (Classical.propDecidable _) 0 1

/-- Number of nonzero rows of `T : Fin d → Fin d → K.Carrier`. -/
private noncomputable def nonzeroRows (K : FieldS) {d : Nat}
    (T : Fin d → Fin d → K.Carrier) : Nat :=
  nonzeroRowsGo K T d (Nat.le_refl d)

private lemma nonzeroRows_zero_imp (K : FieldS) {d : Nat}
    (T : Fin d → Fin d → K.Carrier) (h : nonzeroRows K T = 0) :
    ∀ i : Fin d, T i = vecZero K d := by
  have hgo : ∀ (k : Nat) (hk : k ≤ d),
      nonzeroRowsGo K T k hk = 0 → ∀ i : Fin d, i.val < k → T i = vecZero K d := by
    intro k
    induction k with
    | zero => intro _ _ i hi; omega
    | succ r ih =>
      intro hr h0 i hi
      simp only [nonzeroRowsGo] at h0
      have h1 : nonzeroRowsGo K T r (Nat.le_of_succ_le hr) = 0 := by omega
      have h2 : (@ite _ (T ⟨r, hr⟩ = vecZero K d) (Classical.propDecidable _) 0 1) = 0 := by omega
      by_cases hir : i.val < r
      · exact ih (Nat.le_of_succ_le hr) h1 i hir
      · have hieq : i = ⟨r, hr⟩ := Fin.ext (show i.val = r by omega)
        subst hieq
        exact Classical.byContradiction (fun hne => by
          simp only [hne, ↓reduceIte] at h2; omega)
  intro i
  exact hgo d (Nat.le_refl d) h i i.isLt

private lemma nonzeroRows_lt (K : FieldS) {d : Nat}
    (T T' : Fin d → Fin d → K.Carrier)
    (hsub : ∀ i, T i = vecZero K d → T' i = vecZero K d)
    (i0 : Fin d) (h0 : T i0 ≠ vecZero K d) (h0' : T' i0 = vecZero K d) :
    nonzeroRows K T' < nonzeroRows K T := by
  have hgo : ∀ (k : Nat) (hk : k ≤ d),
      nonzeroRowsGo K T' k hk ≤ nonzeroRowsGo K T k hk ∧
      (i0.val < k → nonzeroRowsGo K T' k hk < nonzeroRowsGo K T k hk) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Nat.le_refl 0, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨hle, hlt⟩ := ih (Nat.le_of_succ_le hr)
      simp only [nonzeroRowsGo]
      have hterm : (@ite _ (T' ⟨r, hr⟩ = vecZero K d) (Classical.propDecidable _) 0 1) ≤
                   (@ite _ (T ⟨r, hr⟩ = vecZero K d) (Classical.propDecidable _) 0 1) := by
        by_cases ht : T ⟨r, hr⟩ = vecZero K d
        · have ht' := hsub ⟨r, hr⟩ ht
          simp only [ht, ht', ↓reduceIte, Nat.le_refl]
        · simp only [ht, ↓reduceIte]
          by_cases ht' : T' ⟨r, hr⟩ = vecZero K d <;> simp only [ht', ↓reduceIte] <;> omega
      constructor
      · omega
      · intro hi0
        by_cases hlt_r : i0.val < r
        · have := hlt hlt_r; omega
        · have heq : (⟨r, hr⟩ : Fin d) = i0 := Fin.ext (show r = i0.val by omega)
          rw [heq]
          simp only [h0, h0', ↓reduceIte]
          omega
  exact (hgo d (Nat.le_refl d)).2 i0.isLt

private lemma nonzeroRows_le (K : FieldS) {d : Nat}
    (T T' : Fin d → Fin d → K.Carrier)
    (hsub : ∀ i, T i = vecZero K d → T' i = vecZero K d) :
    nonzeroRows K T' ≤ nonzeroRows K T := by
  have hgo : ∀ (k : Nat) (hk : k ≤ d),
      nonzeroRowsGo K T' k hk ≤ nonzeroRowsGo K T k hk := by
    intro k
    induction k with
    | zero => intro _; exact Nat.le_refl 0
    | succ r ih =>
      intro hr
      have hle := ih (Nat.le_of_succ_le hr)
      simp only [nonzeroRowsGo]
      by_cases ht : T ⟨r, hr⟩ = vecZero K d
      · have ht' := hsub ⟨r, hr⟩ ht
        simp only [ht, ht', ↓reduceIte]; omega
      · simp only [ht, ↓reduceIte]
        by_cases ht' : T' ⟨r, hr⟩ = vecZero K d <;> simp only [ht', ↓reduceIte] <;> omega
  exact hgo d (Nat.le_refl d)

private lemma phiMap_inj_aux (K : FieldS) {m : Nat} (A : FinDimAlg K ((2 * m) * (2 * m)))
    (hCent : IsCentral K ((2 * m) * (2 * m)) A)
    (hDiv : IsDivision K ((2 * m) * (2 * m)) A)
    (S : SympInv K m A) :
    ∀ (r : Nat) (T : Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier),
      nonzeroRows K T ≤ r →
      (∀ k l, phiMap K A S T k l = K.zero) →
      ∀ i, T i = vecZero K ((2 * m) * (2 * m)) := by
  intro r
  induction r with
  | zero =>
    intro T hr _
    exact nonzeroRows_zero_imp K T (Nat.eq_zero_of_le_zero hr)
  | succ n ih =>
    intro T hr hphi
    by_cases hall : ∀ i, T i = vecZero K ((2 * m) * (2 * m))
    · exact hall
    · exfalso
      have hex : ∃ i0, T i0 ≠ vecZero K ((2 * m) * (2 * m)) :=
        Classical.byContradiction (fun h => hall fun i =>
          Classical.byContradiction (fun hne => h ⟨i, hne⟩))
      obtain ⟨i0, hi0⟩ := hex
      have hact : ∀ x k, kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T i)) k) = K.zero := by
        intro x k
        have h := congrFun (phiMap_apply K A S T x) k
        rw [← h]
        rw [kSum_congr K (g := fun _ => K.zero) (fun l => by rw [hphi k l, k_zero_mul])]
        exact kSum_zero K
      have hw0_ne : S.sigma (T i0) ≠ vecZero K ((2 * m) * (2 * m)) := by
        intro h
        apply hi0
        rw [← S.sigma_invol (T i0), h, sigma_zero]
      obtain ⟨u0, hu0, _⟩ := hDiv (S.sigma (T i0)) hw0_ne
      let T' : Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier :=
        fun i => S.sigma (A.mul (S.sigma (T i)) u0)
      have hT'_sigma : ∀ i, S.sigma (T' i) = A.mul (S.sigma (T i)) u0 := fun i => S.sigma_invol _
      have hT'_sub : ∀ i, T i = vecZero K _ → T' i = vecZero K _ := by
        intro i hi
        simp only [T', hi, sigma_zero, alg_mul_zero_left]
      have hT'_rows : nonzeroRows K T' ≤ n + 1 :=
        Nat.le_trans (nonzeroRows_le K T T' hT'_sub) hr
      have hT'_i0_ne : T' i0 ≠ vecZero K _ := by
        intro h
        have h1 : S.sigma (T' i0) = vecZero K _ := by rw [h, sigma_zero]
        rw [hT'_sigma, hu0] at h1
        exact A.one_ne_zero h1
      have hact' : ∀ x, (fun k => kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T' i)) k)) =
          vecZero K _ := by
        intro x
        have hsum : (fun k => kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T' i)) k)) =
            A.mul (fun k => kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T i)) k)) u0 := by
          have hL : (fun k => kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T i)) k)) =
              linComb K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T i))) (fun _ => K.one) := by
            funext k; simp only [linComb, K.one_mul]
          rw [hL, alg_mul_linComb_left]
          funext k; simp only [linComb, K.one_mul, hT'_sigma, A.mul_assoc]
        rw [hsum]
        have h0 : (fun k => kSum K (fun i => A.mul (A.mul (stdBasis K i) x) (S.sigma (T i)) k)) =
            vecZero K _ := by funext k; exact hact x k
        rw [h0, alg_mul_zero_left]
      -- Every `S.sigma (T' i)` is central!
      have hcentral_i : ∀ i c, A.mul c (S.sigma (T' i)) = A.mul (S.sigma (T' i)) c := by
        intro i c
        let T'' : Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier :=
          fun j => S.sigma (vecAdd K (A.mul c (S.sigma (T' j))) (vecNeg K (A.mul (S.sigma (T' j)) c)))
        have hT''_sigma : ∀ j, S.sigma (T'' j) =
            vecAdd K (A.mul c (S.sigma (T' j))) (vecNeg K (A.mul (S.sigma (T' j)) c)) :=
          fun j => S.sigma_invol _
        have hT''_sub : ∀ j, T' j = vecZero K _ → T'' j = vecZero K _ := by
          intro j hj
          simp only [T'', hj, sigma_zero, alg_mul_zero_right, alg_mul_zero_left]
          have hneg0 : vecNeg K (vecZero K ((2 * m) * (2 * m))) = vecZero K _ := by
            funext k; exact k_neg_zero K
          rw [hneg0, vecAdd_zero, sigma_zero]
        have hT''_i0 : T'' i0 = vecZero K _ := by
          simp only [T'', hT'_sigma, hu0, A.mul_one, A.one_mul, vecAdd_neg_cancel, sigma_zero]
        have hT''_rows : nonzeroRows K T'' ≤ n := by
          have hlt := nonzeroRows_lt K T' T'' hT''_sub i0 hT'_i0_ne hT''_i0
          omega
        have hphi'' : ∀ k l, phiMap K A S T'' k l = K.zero := by
          intro k l
          have happ := congrFun (phiMap_apply K A S T'' (stdBasis K l)) k
          have hlhs : kSum K (fun r => K.mul (phiMap K A S T'' k r) (stdBasis K l r)) =
              phiMap K A S T'' k l := by
            rw [kSum_single K _ l]
            · simp only [stdBasis, ↓reduceIte, k_mul_one]
            · intro r hr; simp only [stdBasis, hr, ↓reduceIte, k_mul_zero]
          rw [hlhs] at happ
          rw [happ]
          have hterm : ∀ j,
              A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T'' j)) k =
              K.add (A.mul (A.mul (stdBasis K j) (A.mul (stdBasis K l) c)) (S.sigma (T' j)) k)
                    (K.neg (A.mul (A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j))) c k)) := by
            intro j
            rw [hT''_sigma, A.mul_add_right, alg_mul_neg_right]
            have ha1 : A.mul (A.mul (stdBasis K j) (stdBasis K l)) (A.mul c (S.sigma (T' j))) =
                A.mul (A.mul (stdBasis K j) (A.mul (stdBasis K l) c)) (S.sigma (T' j)) := by
              rw [A.mul_assoc (stdBasis K j), ← A.mul_assoc (stdBasis K l), ← A.mul_assoc (stdBasis K j)]
            have ha2 : A.mul (A.mul (stdBasis K j) (stdBasis K l)) (A.mul (S.sigma (T' j)) c) =
                A.mul (A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j))) c := by
              rw [← A.mul_assoc]
            rw [ha1, ha2]; rfl
          rw [kSum_congr K hterm, kSum_add, kSum_neg]
          have h1 := congrFun (hact' (A.mul (stdBasis K l) c)) k
          have h2_vec : (fun k => kSum K (fun j =>
              A.mul (A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j))) c k)) =
              A.mul (fun k => kSum K (fun j =>
                A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j)) k)) c := by
            have hL : (fun k => kSum K (fun j =>
                A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j)) k)) =
                linComb K (fun j => A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j)))
                  (fun _ => K.one) := by funext r; simp only [linComb, K.one_mul]
            rw [hL, alg_mul_linComb_left]
            funext r; simp only [linComb, K.one_mul]
          have h2 : kSum K (fun j =>
              A.mul (A.mul (A.mul (stdBasis K j) (stdBasis K l)) (S.sigma (T' j))) c k) = K.zero := by
            have := congrFun h2_vec k
            rw [this, hact' (stdBasis K l), alg_mul_zero_left]
            rfl
          rw [h1, h2, k_neg_zero]; exact K.zero_add K.zero
        have hall'' := ih T'' hT''_rows hphi'' i
        have hzero : S.sigma (T'' i) = vecZero K _ := by rw [hall'', sigma_zero]
        rw [hT''_sigma] at hzero
        funext k
        exact (k_sub_eq_zero_iff K _ _).mp (congrFun hzero k)
      -- By centrality, each `S.sigma (T' i) = λ_i · 1`.
      have hlam : ∀ i, ∃ c : K.Carrier, S.sigma (T' i) = vecSmul K c A.one :=
        fun i => hCent (S.sigma (T' i)) (fun c => (hcentral_i i c).symm)
      -- Evaluate `hact' A.one` at `i0`: gives `λ_{i0} = 0`, contradicting `S.sigma (T' i0) = A.one`.
      have hscalar_term : ∀ i, ∃ c : K.Carrier,
          A.mul (A.mul (stdBasis K i) A.one) (S.sigma (T' i)) = vecSmul K c (stdBasis K i) := by
        intro i
        obtain ⟨c, hc⟩ := hlam i
        refine ⟨c, ?_⟩
        rw [A.mul_one, hc, A.mul_smul_right, A.mul_one]
      have hi0_eval := congrFun (hact' A.one) i0
      have hcollapse : kSum K (fun i => A.mul (A.mul (stdBasis K i) A.one) (S.sigma (T' i)) i0) =
          A.mul (A.mul (stdBasis K i0) A.one) (S.sigma (T' i0)) i0 := by
        apply kSum_single K
        intro i hi
        obtain ⟨c, hc⟩ := hscalar_term i
        rw [hc]
        have hne : i0 ≠ i := fun h => hi h.symm
        simp only [vecSmul, stdBasis, hne, ↓reduceIte, k_mul_zero]
      rw [hcollapse, A.mul_one, hT'_sigma, hu0, A.mul_one] at hi0_eval
      simp only [stdBasis, ↓reduceIte, vecZero] at hi0_eval
      exact K.zero_ne_one hi0_eval.symm

/-- Flatten `Fin d → Fin d → K.Carrier` to `Fin (d * d) → K.Carrier`. -/
private def matToVec (K : FieldS) {d : Nat} (M : Fin d → Fin d → K.Carrier) :
    Fin (d * d) → K.Carrier :=
  fun idx =>
    have hd : 0 < d := by
      have := idx.isLt
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp only [Nat.zero_mul] at this; omega
      · exact hpos
    M ⟨idx.val / d, Nat.div_lt_of_lt_mul idx.isLt⟩ ⟨idx.val % d, Nat.mod_lt idx.val hd⟩

/-- Unflatten `Fin (d * d) → K.Carrier` to `Fin d → Fin d → K.Carrier`. -/
private def vecToMat (K : FieldS) {d : Nat} (v : Fin (d * d) → K.Carrier) :
    Fin d → Fin d → K.Carrier :=
  fun i j => v ⟨i.val * d + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * d + j.val < i.val * d + d := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d * d := Nat.mul_le_mul_right d hi⟩

private lemma vecToMat_matToVec (K : FieldS) {d : Nat} (M : Fin d → Fin d → K.Carrier) :
    vecToMat K (matToVec K M) = M := by
  funext i j
  simp only [vecToMat, matToVec]
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have h1 : (i.val * d + j.val) / d = i.val := by
    rw [Nat.mul_comm i.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have h2 : (i.val * d + j.val) % d = j.val := by
    rw [Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

private lemma matToVec_vecToMat (K : FieldS) {d : Nat} (v : Fin (d * d) → K.Carrier) :
    matToVec K (vecToMat K v) = v := by
  funext idx
  simp only [matToVec, vecToMat]
  congr 1
  apply Fin.ext
  have h := Nat.div_add_mod idx.val d
  rw [Nat.mul_comm] at h
  exact h

private lemma part1_proof (K : FieldS) (m : Nat) (A : FinDimAlg K ((2 * m) * (2 * m)))
    (hCent : IsCentral K ((2 * m) * (2 * m)) A)
    (hDiv : IsDivision K ((2 * m) * (2 * m)) A)
    (hSymp : Nonempty (SympInv K m A)) :
    HasSplitSquare K ((2 * m) * (2 * m)) A := by
  obtain ⟨S⟩ := hSymp
  refine ⟨phiMap K A S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- additivity
    intro T1 T2 k l
    simp only [phiMap]
    rw [← kSum_add]
    apply kSum_congr K; intro i
    rw [← kSum_add]
    apply kSum_congr K; intro j
    exact k_right_distrib K (T1 i j) (T2 i j) _
  · -- scalar homogeneity
    intro c T k l
    simp only [phiMap]
    rw [← kSum_mul_left]
    apply kSum_congr K; intro i
    rw [← kSum_mul_left]
    apply kSum_congr K; intro j
    exact K.mul_assoc c (T i j) _
  · -- preserves identity `1 ⊗ 1`
    funext k l
    have h1 : phiMap K A S (tensorSqOne K A) k l =
        A.mul (A.mul A.one (stdBasis K l)) (S.sigma A.one) k := by
      have h := congrFun (phiMap_apply K A S (tensorSqOne K A) (stdBasis K l)) k
      have hlhs : kSum K (fun r => K.mul (phiMap K A S (tensorSqOne K A) k r) (stdBasis K l r)) =
          phiMap K A S (tensorSqOne K A) k l := by
        rw [kSum_single K _ l]
        · simp only [stdBasis, ↓reduceIte, k_mul_one]
        · intro r hr; simp only [stdBasis, hr, ↓reduceIte, k_mul_zero]
      rw [hlhs] at h; rw [h]
      have hrow : ∀ i, S.sigma (tensorSqOne K A i) = vecSmul K (A.one i) (S.sigma A.one) := by
        intro i
        have heq : tensorSqOne K A i = vecSmul K (A.one i) A.one := rfl
        rw [heq, S.sigma_smul]
      have hsum : (fun k => kSum K (fun i =>
            A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma (tensorSqOne K A i)) k)) =
          A.mul (A.mul A.one (stdBasis K l)) (S.sigma A.one) := by
        have hA1 : A.one = linComb K (fun i => stdBasis K i) A.one := vec_expand K A.one
        have hR : A.mul (A.mul A.one (stdBasis K l)) (S.sigma A.one) =
            linComb K (fun i => A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma A.one)) A.one := by
          calc A.mul (A.mul A.one (stdBasis K l)) (S.sigma A.one)
              = A.mul (A.mul (linComb K (fun i => stdBasis K i) A.one) (stdBasis K l)) (S.sigma A.one) := by rw [← hA1]
            _ = A.mul (linComb K (fun i => A.mul (stdBasis K i) (stdBasis K l)) A.one) (S.sigma A.one) := by
                rw [alg_mul_linComb_left]
            _ = linComb K (fun i => A.mul (A.mul (stdBasis K i) (stdBasis K l)) (S.sigma A.one)) A.one := by
                rw [alg_mul_linComb_left]
        rw [hR]
        funext r
        simp only [linComb]
        apply kSum_congr K; intro i
        rw [hrow i, A.mul_smul_right]; rfl
      exact congrFun hsum k
    rw [h1, sigma_one K S, A.one_mul, A.mul_one]
    rfl
  · -- preserves multiplication
    intro T1 T2
    funext k l
    have hact_mat : ∀ (M N : Fin ((2 * m) * (2 * m)) → Fin ((2 * m) * (2 * m)) → K.Carrier)
        (k l : Fin ((2 * m) * (2 * m))),
        matMul K M N k l = kSum K (fun r => K.mul (M k r) (N r l)) := fun _ _ _ _ => rfl
    rw [hact_mat]
    have hphi2 : ∀ r, phiMap K A S T2 r l =
        kSum K (fun i2 => A.mul (A.mul (stdBasis K i2) (stdBasis K l)) (S.sigma (T2 i2)) r) := by
      intro r
      have h := congrFun (phiMap_apply K A S T2 (stdBasis K l)) r
      have hlhs : kSum K (fun s => K.mul (phiMap K A S T2 r s) (stdBasis K l s)) =
          phiMap K A S T2 r l := by
        rw [kSum_single K _ l]
        · simp only [stdBasis, ↓reduceIte, k_mul_one]
        · intro s hs; simp only [stdBasis, hs, ↓reduceIte, k_mul_zero]
      rw [hlhs] at h; exact h
    let v2 : Fin ((2 * m) * (2 * m)) → K.Carrier := fun r => phiMap K A S T2 r l
    have hRHS : kSum K (fun r => K.mul (phiMap K A S T1 k r) (phiMap K A S T2 r l)) =
        kSum K (fun i1 => A.mul (A.mul (stdBasis K i1) v2) (S.sigma (T1 i1)) k) :=
      congrFun (phiMap_apply K A S T1 v2) k
    rw [hRHS]
    -- Expand both sides as 4-fold sum over (i1, j1, i2, j2)
    have hv2_eq : v2 = linComb K (fun i2 =>
        linComb K (fun j2 =>
          A.mul (A.mul (stdBasis K i2) (stdBasis K l)) (S.sigma (stdBasis K j2))) (T2 i2))
        (fun _ => K.one) := by
      funext r
      simp only [v2, phiMap, linComb, K.one_mul]
    have hRHS2 : kSum K (fun i1 => A.mul (A.mul (stdBasis K i1) v2) (S.sigma (T1 i1)) k) =
        kSum K (fun i1 => kSum K (fun j1 => kSum K (fun i2 => kSum K (fun j2 =>
          K.mul (K.mul (T1 i1 j1) (T2 i2 j2))
            (A.mul (A.mul (A.mul (stdBasis K i1) (stdBasis K i2)) (stdBasis K l))
                   (S.sigma (A.mul (stdBasis K j1) (stdBasis K j2))) k))))) := by
      apply kSum_congr K; intro i1
      have hTi1 : S.sigma (T1 i1) = linComb K (fun j1 => S.sigma (stdBasis K j1)) (T1 i1) := by
        conv => lhs; rw [vec_expand K (T1 i1)]
        exact sigma_linComb K S _ _
      have hvec : A.mul (A.mul (stdBasis K i1) v2) (S.sigma (T1 i1)) =
          linComb K (fun j1 => linComb K (fun i2 => linComb K (fun j2 =>
            A.mul (A.mul (A.mul (stdBasis K i1) (stdBasis K i2)) (stdBasis K l))
                  (S.sigma (A.mul (stdBasis K j1) (stdBasis K j2)))) (T2 i2)) (fun _ => K.one)) (T1 i1) := by
        rw [hTi1, alg_mul_linComb_right]
        congr 1; funext j1
        rw [hv2_eq, alg_mul_linComb_right, alg_mul_linComb_left]
        congr 1; funext i2
        rw [alg_mul_linComb_right, alg_mul_linComb_left]
        congr 1; funext j2
        rw [S.sigma_mul, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc, ← A.mul_assoc (stdBasis K i1) (stdBasis K i2)]
      have hk := congrFun hvec k
      rw [hk]
      simp only [linComb, K.one_mul]
      apply kSum_congr K; intro j1
      rw [← kSum_mul_left]
      apply kSum_congr K; intro i2
      rw [← kSum_mul_left]
      apply kSum_congr K; intro j2
      exact (K.mul_assoc (T1 i1 j1) (T2 i2 j2) _).symm
    rw [hRHS2]
    -- Expand LHS `phiMap K A S (tensorSqMul K A T1 T2) k l` into the same 4-fold sum!
    simp only [phiMap, tensorSqMul]
    have hLHS :
        kSum K (fun a => kSum K (fun b =>
          K.mul (kSum K (fun i1 => kSum K (fun j1 => kSum K (fun i2 => kSum K (fun j2 =>
            K.mul (K.mul (T1 i1 j1) (T2 i2 j2))
              (K.mul (A.mul (stdBasis K i1) (stdBasis K i2) a)
                     (A.mul (stdBasis K j1) (stdBasis K j2) b)))))))
            (A.mul (A.mul (stdBasis K a) (stdBasis K l)) (S.sigma (stdBasis K b)) k))) =
        kSum K (fun i1 => kSum K (fun j1 => kSum K (fun i2 => kSum K (fun j2 =>
          K.mul (K.mul (T1 i1 j1) (T2 i2 j2))
            (kSum K (fun a => kSum K (fun b =>
              K.mul (K.mul (A.mul (stdBasis K i1) (stdBasis K i2) a)
                           (A.mul (stdBasis K j1) (stdBasis K j2) b))
                (A.mul (A.mul (stdBasis K a) (stdBasis K l)) (S.sigma (stdBasis K b)) k)))))))) := by
      -- Push inner sums out step by step
      have push1 : ∀ a b,
          K.mul (kSum K (fun i1 => kSum K (fun j1 => kSum K (fun i2 => kSum K (fun j2 =>
            K.mul (K.mul (T1 i1 j1) (T2 i2 j2))
              (K.mul (A.mul (stdBasis K i1) (stdBasis K i2) a)
                     (A.mul (stdBasis K j1) (stdBasis K j2) b)))))))
            (A.mul (A.mul (stdBasis K a) (stdBasis K l)) (S.sigma (stdBasis K b)) k) =
          kSum K (fun i1 => kSum K (fun j1 => kSum K (fun i2 => kSum K (fun j2 =>
            K.mul (K.mul (T1 i1 j1) (T2 i2 j2))
              (K.mul (K.mul (A.mul (stdBasis K i1) (stdBasis K i2) a)
                            (A.mul (stdBasis K j1) (stdBasis K j2) b))
                (A.mul (A.mul (stdBasis K a) (stdBasis K l)) (S.sigma (stdBasis K b)) k)))))) := by
        intro a b
        rw [← kSum_mul_right]; apply kSum_congr K; intro i1
        rw [← kSum_mul_right]; apply kSum_congr K; intro j1
        rw [← kSum_mul_right]; apply kSum_congr K; intro i2
        rw [← kSum_mul_right]; apply kSum_congr K; intro j2
        exact K.mul_assoc _ _ _
      rw [kSum_congr K (fun a => kSum_congr K (fun b => push1 a b))]
      -- Swap (a, b) past (i1, j1, i2, j2)
      have swap_ab : ∀ {n1 n2 n3 : Nat} (g : Fin n1 → Fin n2 → Fin n3 → K.Carrier),
          kSum K (fun a => kSum K (fun b => kSum K (fun c => g a b c))) =
          kSum K (fun c => kSum K (fun a => kSum K (fun b => g a b c))) := by
        intro n1 n2 n3 g
        rw [kSum_congr K (fun a => kSum_comm K (fun b c => g a b c)), kSum_comm K]
      rw [swap_ab]
      apply kSum_congr K; intro i1
      rw [swap_ab]
      apply kSum_congr K; intro j1
      rw [swap_ab]
      apply kSum_congr K; intro i2
      rw [swap_ab]
      apply kSum_congr K; intro j2
      rw [← kSum_mul_left]
      apply kSum_congr K; intro a
      rw [← kSum_mul_left]
    rw [hLHS]
    apply kSum_congr K; intro i1
    apply kSum_congr K; intro j1
    apply kSum_congr K; intro i2
    apply kSum_congr K; intro j2
    congr 1
    have hprod_expand :
        A.mul (A.mul (A.mul (stdBasis K i1) (stdBasis K i2)) (stdBasis K l))
              (S.sigma (A.mul (stdBasis K j1) (stdBasis K j2))) =
        linComb K (fun a => linComb K (fun b =>
          A.mul (A.mul (stdBasis K a) (stdBasis K l)) (S.sigma (stdBasis K b)))
            (A.mul (stdBasis K j1) (stdBasis K j2)))
          (A.mul (stdBasis K i1) (stdBasis K i2)) := by
      have ha := vec_expand K (A.mul (stdBasis K i1) (stdBasis K i2))
      have hb := vec_expand K (A.mul (stdBasis K j1) (stdBasis K j2))
      conv => lhs; rw [ha, hb, sigma_linComb K S]
      rw [alg_mul_linComb_left, alg_mul_linComb_left]
      congr 1; funext a
      exact alg_mul_linComb_right K A _ _ _
    have hk := congrFun hprod_expand k
    rw [hk]
    simp only [linComb]
    apply kSum_congr K; intro a
    rw [← kSum_mul_left]
    apply kSum_congr K; intro b
    exact K.mul_assoc _ _ _
  · -- injectivity
    intro T1 T2 hEq
    let D := fun i j => K.add (T1 i j) (K.neg (T2 i j))
    have hD : ∀ k l, phiMap K A S D k l = K.zero := by
      intro k l
      have h1 : phiMap K A S D k l =
          K.add (phiMap K A S T1 k l) (K.neg (phiMap K A S T2 k l)) := by
        simp only [phiMap, D]
        rw [← kSum_neg, ← kSum_add]
        apply kSum_congr K; intro i
        rw [← kSum_neg, ← kSum_add]
        apply kSum_congr K; intro j
        rw [k_right_distrib, k_neg_mul]
      rw [h1, hEq, K.add_neg_cancel]
    have hall := phiMap_inj_aux K A hCent hDiv S (nonzeroRows K D) D (Nat.le_refl _) hD
    funext i j
    exact (k_sub_eq_zero_iff K _ _).mp (congrFun (hall i) j)
  · -- surjectivity via `lin_inj_surj`
    intro M
    let d := (2 * m) * (2 * m)
    let L : (Fin (d * d) → K.Carrier) → (Fin (d * d) → K.Carrier) :=
      fun v => matToVec K (phiMap K A S (vecToMat K v))
    have hL_add : ∀ u v, L (vecAdd K u v) = vecAdd K (L u) (L v) := by
      intro u v; funext idx
      simp only [L, matToVec, vecToMat, vecAdd, phiMap]
      rw [← kSum_add]; apply kSum_congr K; intro i
      rw [← kSum_add]; apply kSum_congr K; intro j
      exact k_right_distrib K _ _ _
    have hL_smul : ∀ c u, L (vecSmul K c u) = vecSmul K c (L u) := by
      intro c u; funext idx
      simp only [L, matToVec, vecToMat, vecSmul, phiMap]
      rw [← kSum_mul_left]; apply kSum_congr K; intro i
      rw [← kSum_mul_left]; apply kSum_congr K; intro j
      exact K.mul_assoc c _ _
    have hL_inj : ∀ u, L u = vecZero K (d * d) → u = vecZero K (d * d) := by
      intro u hu
      have hphi0 : ∀ k l, phiMap K A S (vecToMat K u) k l = K.zero := by
        intro k l
        have h1 : vecToMat K (L u) k l = phiMap K A S (vecToMat K u) k l := by
          simp only [L, vecToMat_matToVec]
        rw [← h1, hu]; rfl
      have hall := phiMap_inj_aux K A hCent hDiv S (nonzeroRows K (vecToMat K u))
        (vecToMat K u) (Nat.le_refl _) hphi0
      rw [← matToVec_vecToMat K u]
      funext idx
      simp only [matToVec]
      exact congrFun (hall _) _
    obtain ⟨v, hv⟩ := lin_inj_surj K (d * d) L hL_add hL_smul hL_inj (matToVec K M)
    refine ⟨vecToMat K v, ?_⟩
    have h1 := congrArg (vecToMat K) hv
    simp only [L, vecToMat_matToVec] at h1
    exact h1

/-! ## Section 3: Part 3 (ABHN obstruction) & Part 4 (Hamilton quaternions over Q) -/

private lemma part3_proof (K : FieldS) (hABHN : SatisfiesABHN2 K) (m : Nat) (hm : 2 ≤ m) :
    ¬ RealizesAnisoC K m (titsIndexC_aniso m) := by
  rintro ⟨_, A, hCent, hDiv, hSymp⟩
  have hSplit := part1_proof K m A hCent hDiv hSymp
  have hle := hABHN (2 * m) A hCent hDiv hSplit
  omega

private lemma ratQ_mk_eq_zero_iff (a : RatPair) :
    Quotient.mk ratSetoid a = ratQ.zero ↔ a.num = 0 := by
  constructor
  · intro h
    have hr : ratRel a ⟨0, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    simp only [ratRel, Int.zero_mul] at hr
    omega
  · intro h
    apply Quotient.sound
    show a.num * (1 : Int) = 0 * (a.den : Int)
    rw [h, Int.zero_mul, Int.zero_mul]

private lemma ratQ_sq_nonneg_num (a : RatPair) : 0 ≤ a.num * a.num := by
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a.num := by omega
    have h3 : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg h2 h2
    rw [Int.neg_mul_neg] at h3
    exact h3

private lemma ratQ_sum_four_sq_eq_zero (a b c d : ratQ.Carrier)
    (h : ratQ.add (ratQ.add (ratQ.mul a a) (ratQ.mul b b))
                  (ratQ.add (ratQ.mul c c) (ratQ.mul d d)) = ratQ.zero) :
    a = ratQ.zero ∧ b = ratQ.zero ∧ c = ratQ.zero ∧ d = ratQ.zero := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.inductionOn d (fun s hpqrs => ?_)) h
  have hnum := (ratQ_mk_eq_zero_iff _).mp hpqrs
  dsimp only at hnum
  simp only [Int.natCast_mul, Int.add_mul] at hnum
  have hp : 0 ≤ p.num * p.num * ((q.den : Int) * (q.den : Int)) *
      (((r.den : Int) * (r.den : Int)) * ((s.den : Int) * (s.den : Int))) :=
    Int.mul_nonneg (Int.mul_nonneg (ratQ_sq_nonneg_num p) (by have := q.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (by have := r.den_pos; exact Int.mul_nonneg (by omega) (by omega))
                      (by have := s.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
  have hq : 0 ≤ q.num * q.num * ((p.den : Int) * (p.den : Int)) *
      (((r.den : Int) * (r.den : Int)) * ((s.den : Int) * (s.den : Int))) :=
    Int.mul_nonneg (Int.mul_nonneg (ratQ_sq_nonneg_num q) (by have := p.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (by have := r.den_pos; exact Int.mul_nonneg (by omega) (by omega))
                      (by have := s.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
  have hr : 0 ≤ r.num * r.num * ((s.den : Int) * (s.den : Int)) *
      (((p.den : Int) * (p.den : Int)) * ((q.den : Int) * (q.den : Int))) :=
    Int.mul_nonneg (Int.mul_nonneg (ratQ_sq_nonneg_num r) (by have := s.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (by have := p.den_pos; exact Int.mul_nonneg (by omega) (by omega))
                      (by have := q.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
  have hs : 0 ≤ s.num * s.num * ((r.den : Int) * (r.den : Int)) *
      (((p.den : Int) * (p.den : Int)) * ((q.den : Int) * (q.den : Int))) :=
    Int.mul_nonneg (Int.mul_nonneg (ratQ_sq_nonneg_num s) (by have := r.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (by have := p.den_pos; exact Int.mul_nonneg (by omega) (by omega))
                      (by have := q.den_pos; exact Int.mul_nonneg (by omega) (by omega)))
  have hp0 : p.num * p.num * ((q.den : Int) * (q.den : Int)) *
      (((r.den : Int) * (r.den : Int)) * ((s.den : Int) * (s.den : Int))) = 0 := by omega
  have hq0 : q.num * q.num * ((p.den : Int) * (p.den : Int)) *
      (((r.den : Int) * (r.den : Int)) * ((s.den : Int) * (s.den : Int))) = 0 := by omega
  have hr0 : r.num * r.num * ((s.den : Int) * (s.den : Int)) *
      (((p.den : Int) * (p.den : Int)) * ((q.den : Int) * (q.den : Int))) = 0 := by omega
  have hs0 : s.num * s.num * ((r.den : Int) * (r.den : Int)) *
      (((p.den : Int) * (p.den : Int)) * ((q.den : Int) * (q.den : Int))) = 0 := by omega
  have hdp : (p.den : Int) ≠ 0 := by have := p.den_pos; omega
  have hdq : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  have hdr : (r.den : Int) ≠ 0 := by have := r.den_pos; omega
  have hds : (s.den : Int) ≠ 0 := by have := s.den_pos; omega
  have hmul_ne : ∀ {x y : Int}, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := fun hx hy hxy => by
    rcases Int.mul_eq_zero.mp hxy with h1 | h2
    · exact hx h1
    · exact hy h2
  have hsq_eq0 : ∀ {x c : Int}, c ≠ 0 → x * x * c = 0 → x = 0 := fun hc hxc => by
    rcases Int.mul_eq_zero.mp hxc with hxx | hc0
    · rcases Int.mul_eq_zero.mp hxx with h1 | h1 <;> exact h1
    · exact absurd hc0 hc
  have hpn : p.num = 0 := hsq_eq0 (hmul_ne (hmul_ne hdq hdq) (hmul_ne (hmul_ne hdr hdr) (hmul_ne hds hds)))
    (by rw [← Int.mul_assoc]; exact hp0)
  have hqn : q.num = 0 := hsq_eq0 (hmul_ne (hmul_ne hdp hdp) (hmul_ne (hmul_ne hdr hdr) (hmul_ne hds hds)))
    (by rw [← Int.mul_assoc]; exact hq0)
  have hrn : r.num = 0 := hsq_eq0 (hmul_ne (hmul_ne hds hds) (hmul_ne (hmul_ne hdp hdp) (hmul_ne hdq hdq)))
    (by rw [← Int.mul_assoc]; exact hr0)
  have hsn : s.num = 0 := hsq_eq0 (hmul_ne (hmul_ne hdr hdr) (hmul_ne (hmul_ne hdp hdp) (hmul_ne hdq hdq)))
    (by rw [← Int.mul_assoc]; exact hs0)
  exact ⟨(ratQ_mk_eq_zero_iff p).mpr hpn, (ratQ_mk_eq_zero_iff q).mpr hqn,
         (ratQ_mk_eq_zero_iff r).mpr hrn, (ratQ_mk_eq_zero_iff s).mpr hsn⟩

private lemma ratQ_two_ne_zero : ratQ.add ratQ.one ratQ.one ≠ ratQ.zero := by
  intro h
  have hr : ratRel ⟨1 * 1 + 1 * 1, 1 * 1, Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one⟩
                   ⟨0, 1, Nat.zero_lt_one⟩ := Quotient.exact h
  simp only [ratRel] at hr
  omega

/-- Cayley table index for Hamilton quaternions `(-1, -1)_Q` (Klein 4-group XOR). -/
private def hamIdx (i j : Fin 4) : Fin 4 :=
  match i.val, j.val with
  | 0, _ => j
  | _, 0 => i
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 1 => ⟨2, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Cayley table sign for Hamilton quaternions (`true` = `+1`, `false` = `-1`). -/
private def hamSign (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 1, 1 => false
  | 1, 3 => false
  | 2, 1 => false
  | 2, 2 => false
  | 3, 2 => false
  | 3, 3 => false
  | _, _ => true

private def hamSignVal (b : Bool) : ratQ.Carrier :=
  if b then ratQ.one else ratQ.neg ratQ.one

private lemma hamSignVal_mul (a b : Bool) :
    ratQ.mul (hamSignVal a) (hamSignVal b) = hamSignVal (a == b) := by
  cases a <;> cases b
  · exact (k_neg_mul_neg ratQ ratQ.one ratQ.one).trans (ratQ.one_mul ratQ.one)
  · exact (k_neg_mul ratQ ratQ.one ratQ.one).trans (congrArg ratQ.neg (ratQ.one_mul ratQ.one))
  · exact (k_mul_neg ratQ ratQ.one ratQ.one).trans (congrArg ratQ.neg (ratQ.one_mul ratQ.one))
  · exact ratQ.one_mul ratQ.one

private def hamBasisMul (i j : Fin 4) : Fin 4 → ratQ.Carrier :=
  vecSmul ratQ (hamSignVal (hamSign i j)) (stdBasis ratQ (hamIdx i j))

private def hamMul (x y : Fin 4 → ratQ.Carrier) : Fin 4 → ratQ.Carrier :=
  fun k => kSum ratQ (fun i => kSum ratQ (fun j =>
    ratQ.mul (ratQ.mul (x i) (y j)) (hamBasisMul i j k)))

private lemma hamMul_add_left (x y z : Fin 4 → ratQ.Carrier) :
    hamMul (vecAdd ratQ x y) z = vecAdd ratQ (hamMul x z) (hamMul y z) := by
  funext k; simp only [hamMul, vecAdd]
  rw [← kSum_add]; apply kSum_congr ratQ; intro i
  rw [← kSum_add]; apply kSum_congr ratQ; intro j
  rw [k_right_distrib, k_right_distrib]

private lemma hamMul_add_right (x y z : Fin 4 → ratQ.Carrier) :
    hamMul x (vecAdd ratQ y z) = vecAdd ratQ (hamMul x y) (hamMul x z) := by
  funext k; simp only [hamMul, vecAdd]
  rw [← kSum_add]; apply kSum_congr ratQ; intro i
  rw [← kSum_add]; apply kSum_congr ratQ; intro j
  rw [ratQ.left_distrib, k_right_distrib]

private lemma hamMul_smul_left (c : ratQ.Carrier) (x y : Fin 4 → ratQ.Carrier) :
    hamMul (vecSmul ratQ c x) y = vecSmul ratQ c (hamMul x y) := by
  funext k; simp only [hamMul, vecSmul]
  rw [← kSum_mul_left]; apply kSum_congr ratQ; intro i
  rw [← kSum_mul_left]; apply kSum_congr ratQ; intro j
  rw [ratQ.mul_assoc c (x i), ratQ.mul_assoc c (ratQ.mul (x i) (y j))]

private lemma hamMul_smul_right (c : ratQ.Carrier) (x y : Fin 4 → ratQ.Carrier) :
    hamMul x (vecSmul ratQ c y) = vecSmul ratQ c (hamMul x y) := by
  funext k; simp only [hamMul, vecSmul]
  rw [← kSum_mul_left]; apply kSum_congr ratQ; intro i
  rw [← kSum_mul_left]; apply kSum_congr ratQ; intro j
  rw [← ratQ.mul_assoc (x i), ratQ.mul_comm (x i) c, ratQ.mul_assoc c (x i),
      ratQ.mul_assoc c (ratQ.mul (x i) (y j))]

private lemma hamMul_stdBasis (i j : Fin 4) :
    hamMul (stdBasis ratQ i) (stdBasis ratQ j) = hamBasisMul i j := by
  funext k; simp only [hamMul]
  rw [kSum_single ratQ (fun a => kSum ratQ (fun b =>
    ratQ.mul (ratQ.mul (stdBasis ratQ i a) (stdBasis ratQ j b)) (hamBasisMul a b k))) i]
  · rw [kSum_single ratQ (fun b =>
      ratQ.mul (ratQ.mul (stdBasis ratQ i i) (stdBasis ratQ j b)) (hamBasisMul i b k)) j]
    · simp only [stdBasis, ↓reduceIte, ratQ.one_mul]
    · intro b hb; simp only [stdBasis, hb, ↓reduceIte, k_mul_zero, k_zero_mul]
  · intro a ha
    rw [← kSum_zero ratQ]
    apply kSum_congr ratQ; intro b
    simp only [stdBasis, ha, ↓reduceIte, k_zero_mul]

private lemma hamMul_linComb_left {n : Nat} (v : Fin n → Fin 4 → ratQ.Carrier)
    (c : Fin n → ratQ.Carrier) (y : Fin 4 → ratQ.Carrier) :
    hamMul (linComb ratQ v c) y = linComb ratQ (fun i => hamMul (v i) y) c := by
  funext k; simp only [hamMul, linComb]
  have h1 : ∀ a b,
      ratQ.mul (ratQ.mul (kSum ratQ (fun r => ratQ.mul (c r) (v r a))) (y b)) (hamBasisMul a b k) =
      kSum ratQ (fun r => ratQ.mul (c r) (ratQ.mul (ratQ.mul (v r a) (y b)) (hamBasisMul a b k))) := by
    intro a b
    rw [← kSum_mul_right, ← kSum_mul_right]
    apply kSum_congr ratQ; intro r
    rw [ratQ.mul_assoc (c r) (v r a), ratQ.mul_assoc (c r) (ratQ.mul (v r a) (y b))]
  rw [kSum_congr ratQ (fun a => kSum_congr ratQ (fun b => h1 a b))]
  rw [kSum_congr ratQ (fun a => kSum_comm ratQ (fun b r => _)), kSum_comm ratQ]
  apply kSum_congr ratQ; intro r
  rw [← kSum_mul_left]; apply kSum_congr ratQ; intro a
  rw [← kSum_mul_left]

private lemma hamMul_linComb_right {n : Nat} (x : Fin 4 → ratQ.Carrier)
    (v : Fin n → Fin 4 → ratQ.Carrier) (c : Fin n → ratQ.Carrier) :
    hamMul x (linComb ratQ v c) = linComb ratQ (fun i => hamMul x (v i)) c := by
  funext k; simp only [hamMul, linComb]
  have h1 : ∀ a b,
      ratQ.mul (ratQ.mul (x a) (kSum ratQ (fun r => ratQ.mul (c r) (v r b)))) (hamBasisMul a b k) =
      kSum ratQ (fun r => ratQ.mul (c r) (ratQ.mul (ratQ.mul (x a) (v r b)) (hamBasisMul a b k))) := by
    intro a b
    rw [← kSum_mul_left, ← kSum_mul_right]
    apply kSum_congr ratQ; intro r
    rw [← ratQ.mul_assoc (x a) (c r), ratQ.mul_comm (x a) (c r), ratQ.mul_assoc (c r) (x a),
        ratQ.mul_assoc (c r) (ratQ.mul (x a) (v r b))]
  rw [kSum_congr ratQ (fun a => kSum_congr ratQ (fun b => h1 a b))]
  rw [kSum_congr ratQ (fun a => kSum_comm ratQ (fun b r => _)), kSum_comm ratQ]
  apply kSum_congr ratQ; intro r
  rw [← kSum_mul_left]; apply kSum_congr ratQ; intro a
  rw [← kSum_mul_left]

private lemma hamMul_assoc (x y z : Fin 4 → ratQ.Carrier) :
    hamMul (hamMul x y) z = hamMul x (hamMul y z) := by
  have hbasis : ∀ a b c : Fin 4,
      hamMul (hamMul (stdBasis ratQ a) (stdBasis ratQ b)) (stdBasis ratQ c) =
      hamMul (stdBasis ratQ a) (hamMul (stdBasis ratQ b) (stdBasis ratQ c)) := by
    intro a b c
    rw [hamMul_stdBasis, hamMul_stdBasis]
    simp only [hamBasisMul]
    rw [hamMul_smul_left, hamMul_smul_right, hamMul_stdBasis, hamMul_stdBasis]
    simp only [hamBasisMul, vecSmul_smul, hamSignVal_mul]
    have hidx : hamIdx (hamIdx a b) c = hamIdx a (hamIdx b c) := by
      revert a b c; decide
    have hsgn : (hamSign a b == hamSign (hamIdx a b) c) =
                (hamSign b c == hamSign a (hamIdx b c)) := by
      revert a b c; decide
    rw [hidx, hsgn]
  conv => lhs; rw [vec_expand ratQ x]
  conv => rhs; rw [vec_expand ratQ x]
  rw [hamMul_linComb_left, hamMul_linComb_left, hamMul_linComb_left]
  congr 1; funext a
  conv => lhs; rw [vec_expand ratQ y]
  conv => rhs; rw [vec_expand ratQ y]
  rw [hamMul_linComb_right, hamMul_linComb_left, hamMul_linComb_left, hamMul_linComb_right]
  congr 1; funext b
  conv => lhs; rw [vec_expand ratQ z]
  conv => rhs; rw [vec_expand ratQ z]
  rw [hamMul_linComb_right, hamMul_linComb_right, hamMul_linComb_right]
  congr 1; funext c
  exact hbasis a b c

/-- Hamilton quaternion algebra `(-1, -1)_Q` over `ratQ`. -/
private def hamAlg : FinDimAlg ratQ 4 where
  one := stdBasis ratQ ⟨0, by decide⟩
  mul := hamMul
  mul_assoc := hamMul_assoc
  one_mul := fun x => by
    conv => lhs; rw [vec_expand ratQ x]
    rw [hamMul_linComb_right]
    conv => rhs; rw [vec_expand ratQ x]
    congr 1; funext i
    rw [hamMul_stdBasis]
    have h0 : hamIdx ⟨0, by decide⟩ i = i ∧ hamSign ⟨0, by decide⟩ i = true := by
      revert i; decide
    funext k; simp only [hamBasisMul, h0.1, h0.2, hamSignVal, ↓reduceIte, vecSmul, ratQ.one_mul]
  mul_one := fun x => by
    conv => lhs; rw [vec_expand ratQ x]
    rw [hamMul_linComb_left]
    conv => rhs; rw [vec_expand ratQ x]
    congr 1; funext i
    rw [hamMul_stdBasis]
    have h0 : hamIdx i ⟨0, by decide⟩ = i ∧ hamSign i ⟨0, by decide⟩ = true := by
      revert i; decide
    funext k; simp only [hamBasisMul, h0.1, h0.2, hamSignVal, ↓reduceIte, vecSmul, ratQ.one_mul]
  mul_add_left := hamMul_add_left
  mul_add_right := hamMul_add_right
  mul_smul_left := hamMul_smul_left
  mul_smul_right := hamMul_smul_right
  one_ne_zero := fun h => ratQ.zero_ne_one (congrFun h ⟨0, by decide⟩).symm

/-- Canonical quaternion conjugation `τ_1(a_0 + a_1 i + a_2 j + a_3 k) = a_0 - a_1 i - a_2 j - a_3 k`. -/
private def hamConj (x : Fin 4 → ratQ.Carrier) : Fin 4 → ratQ.Carrier :=
  fun k => if k.val = 0 then x k else ratQ.neg (x k)

private lemma hamConj_add (x y : Fin 4 → ratQ.Carrier) :
    hamConj (vecAdd ratQ x y) = vecAdd ratQ (hamConj x) (hamConj y) := by
  funext k; simp only [hamConj, vecAdd]
  split
  · rfl
  · exact k_neg_add ratQ _ _

private lemma hamConj_smul (c : ratQ.Carrier) (x : Fin 4 → ratQ.Carrier) :
    hamConj (vecSmul ratQ c x) = vecSmul ratQ c (hamConj x) := by
  funext k; simp only [hamConj, vecSmul]
  split
  · rfl
  · exact (k_mul_neg ratQ _ _).symm

private lemma hamConj_invol (x : Fin 4 → ratQ.Carrier) : hamConj (hamConj x) = x := by
  funext k; simp only [hamConj]
  split
  · rfl
  · exact k_neg_neg ratQ _

private lemma hamConj_stdBasis (i : Fin 4) :
    hamConj (stdBasis ratQ i) = vecSmul ratQ (hamSignVal (i.val == 0)) (stdBasis ratQ i) := by
  funext k; simp only [hamConj, vecSmul, stdBasis, hamSignVal]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]
    by_cases h0 : k.val = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, ratQ.one_mul]
    · have h0b : (k.val == 0) = false := beq_false_of_ne h0
      simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte, k_neg_mul, ratQ.one_mul]
  · simp only [hki, ↓reduceIte, k_mul_zero]
    split
    · rfl
    · exact k_neg_zero ratQ

private lemma hamConj_linComb {n : Nat} (v : Fin n → Fin 4 → ratQ.Carrier)
    (c : Fin n → ratQ.Carrier) :
    hamConj (linComb ratQ v c) = linComb ratQ (fun i => hamConj (v i)) c := by
  funext k; simp only [hamConj, linComb]
  split
  · rfl
  · rw [← kSum_neg]; apply kSum_congr ratQ; intro i; exact (k_mul_neg ratQ _ _).symm

private lemma hamConj_mul (x y : Fin 4 → ratQ.Carrier) :
    hamConj (hamAlg.mul x y) = hamAlg.mul (hamConj y) (hamConj x) := by
  have hbasis : ∀ a b : Fin 4,
      hamConj (hamAlg.mul (stdBasis ratQ a) (stdBasis ratQ b)) =
      hamAlg.mul (hamConj (stdBasis ratQ b)) (hamConj (stdBasis ratQ a)) := by
    intro a b
    show hamConj (hamMul (stdBasis ratQ a) (stdBasis ratQ b)) =
         hamMul (hamConj (stdBasis ratQ b)) (hamConj (stdBasis ratQ a))
    rw [hamMul_stdBasis, hamConj_stdBasis, hamConj_stdBasis]
    simp only [hamBasisMul]
    rw [hamConj_smul, hamConj_stdBasis, hamMul_smul_left, hamMul_smul_right,
        hamMul_stdBasis]
    simp only [hamBasisMul, vecSmul_smul, hamSignVal_mul]
    have hidx : hamIdx a b = hamIdx b a := by revert a b; decide
    have hsgn : (hamSign a b == ((hamIdx b a).val == 0)) =
                ((b.val == 0) == ((a.val == 0) == hamSign b a)) := by
      revert a b; decide
    rw [hidx, hsgn]
  conv => lhs; rw [vec_expand ratQ x, vec_expand ratQ y]
  conv => rhs; rw [vec_expand ratQ x, vec_expand ratQ y]
  rw [alg_mul_linComb_left, hamConj_linComb, hamConj_linComb, hamConj_linComb, alg_mul_linComb_right]
  congr 1; funext a
  rw [alg_mul_linComb_right, hamConj_linComb, alg_mul_linComb_left]
  congr 1; funext b
  exact hbasis a b

private lemma kSum_fin4 (K : FieldS) (f : Fin 4 → K.Carrier) :
    kSum K f = K.add (K.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
                     (K.add (f ⟨2, by decide⟩) (f ⟨3, by decide⟩)) := by
  simp only [kSum, K.zero_add]
  have h0 : (Fin.last 0).castSucc.castSucc.castSucc = (⟨0, by decide⟩ : Fin 4) := rfl
  have h1 : (Fin.last 1).castSucc.castSucc = (⟨1, by decide⟩ : Fin 4) := rfl
  have h2 : (Fin.last 2).castSucc = (⟨2, by decide⟩ : Fin 4) := rfl
  have h3 : Fin.last 3 = (⟨3, by decide⟩ : Fin 4) := rfl
  rw [h0, h1, h2, h3, K.add_assoc]

private lemma hamMul_conj_eq (x : Fin 4 → ratQ.Carrier) :
    hamAlg.mul x (hamConj x) =
      vecSmul ratQ
        (ratQ.add (ratQ.add (ratQ.mul (x ⟨0, by decide⟩) (x ⟨0, by decide⟩))
                            (ratQ.mul (x ⟨1, by decide⟩) (x ⟨1, by decide⟩)))
                  (ratQ.add (ratQ.mul (x ⟨2, by decide⟩) (x ⟨2, by decide⟩))
                            (ratQ.mul (x ⟨3, by decide⟩) (x ⟨3, by decide⟩))))
        hamAlg.one := by
  have hkill : ∀ a b : ratQ.Carrier,
      ratQ.add (ratQ.mul a b) (ratQ.neg (ratQ.mul b a)) = ratQ.zero := fun a b => by
    rw [ratQ.mul_comm b a, ratQ.add_neg_cancel]
  funext k
  have hk : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
    rcases k with ⟨v, hv⟩
    match v with
    | 0 => left; rfl
    | 1 => right; left; rfl
    | 2 => right; right; left; rfl
    | 3 => right; right; right; rfl
  rcases hk with rfl | rfl | rfl | rfl
  · show kSum ratQ (fun i => kSum ratQ (fun j =>
      ratQ.mul (ratQ.mul (x i) (hamConj x j)) (hamBasisMul i j ⟨0, by decide⟩))) =
      ratQ.mul _ (stdBasis ratQ (⟨0, by decide⟩ : Fin 4) ⟨0, by decide⟩)
    simp only [kSum_fin4, hamConj, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true,
               show ¬(1 : Nat) = 0 by decide, show ¬(2 : Nat) = 0 by decide,
               show ¬(3 : Nat) = 0 by decide, show ¬(0 : Nat) = 1 by decide,
               show ¬(0 : Nat) = 2 by decide, show ¬(0 : Nat) = 3 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.zero_add, k_add_zero, k_neg_zero,
               k_mul_neg, k_neg_mul, k_neg_neg, ratQ.one_mul]
  · show kSum ratQ (fun i => kSum ratQ (fun j =>
      ratQ.mul (ratQ.mul (x i) (hamConj x j)) (hamBasisMul i j ⟨1, by decide⟩))) =
      ratQ.mul _ (stdBasis ratQ (⟨0, by decide⟩ : Fin 4) ⟨1, by decide⟩)
    simp only [kSum_fin4, hamConj, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true,
               show ¬(1 : Nat) = 0 by decide, show ¬(2 : Nat) = 0 by decide,
               show ¬(3 : Nat) = 0 by decide, show ¬(1 : Nat) = 2 by decide,
               show ¬(1 : Nat) = 3 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.zero_add, k_add_zero, k_neg_zero,
               k_mul_neg, k_neg_mul, k_neg_neg, ratQ.one_mul]
    rw [ratQ.add_comm (ratQ.neg (ratQ.mul (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))), hkill,
        ratQ.add_comm (ratQ.neg (ratQ.mul (x ⟨2, by decide⟩) (x ⟨3, by decide⟩))), hkill,
        ratQ.zero_add]
  · show kSum ratQ (fun i => kSum ratQ (fun j =>
      ratQ.mul (ratQ.mul (x i) (hamConj x j)) (hamBasisMul i j ⟨2, by decide⟩))) =
      ratQ.mul _ (stdBasis ratQ (⟨0, by decide⟩ : Fin 4) ⟨2, by decide⟩)
    simp only [kSum_fin4, hamConj, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true,
               show ¬(2 : Nat) = 0 by decide, show ¬(2 : Nat) = 1 by decide,
               show ¬(2 : Nat) = 3 by decide, show ¬(1 : Nat) = 0 by decide,
               show ¬(3 : Nat) = 0 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.zero_add, k_add_zero, k_neg_zero,
               k_mul_neg, k_neg_mul, k_neg_neg, ratQ.one_mul]
    rw [ratQ.add_comm (ratQ.neg (ratQ.mul (x ⟨0, by decide⟩) (x ⟨2, by decide⟩))),
        ratQ.add_assoc, ← ratQ.add_assoc (ratQ.neg (ratQ.mul (x ⟨0, by decide⟩) (x ⟨2, by decide⟩))),
        ratQ.add_comm (ratQ.neg (ratQ.mul (x ⟨0, by decide⟩) (x ⟨2, by decide⟩))),
        hkill, ratQ.zero_add, hkill]
  · show kSum ratQ (fun i => kSum ratQ (fun j =>
      ratQ.mul (ratQ.mul (x i) (hamConj x j)) (hamBasisMul i j ⟨3, by decide⟩))) =
      ratQ.mul _ (stdBasis ratQ (⟨0, by decide⟩ : Fin 4) ⟨3, by decide⟩)
    simp only [kSum_fin4, hamConj, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true,
               show ¬(3 : Nat) = 0 by decide, show ¬(3 : Nat) = 1 by decide,
               show ¬(3 : Nat) = 2 by decide, show ¬(1 : Nat) = 0 by decide,
               show ¬(2 : Nat) = 0 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.zero_add, k_add_zero, k_neg_zero,
               k_mul_neg, k_neg_mul, k_neg_neg, ratQ.one_mul]
    rw [ratQ.add_assoc, ← ratQ.add_assoc (ratQ.neg (ratQ.mul (x ⟨1, by decide⟩) (x ⟨2, by decide⟩))),
        ratQ.add_comm (ratQ.neg (ratQ.mul (x ⟨1, by decide⟩) (x ⟨2, by decide⟩))),
        hkill, ratQ.zero_add, ratQ.add_comm, hkill]

private lemma hamAlg_div : IsDivision ratQ 4 hamAlg := by
  intro x hx
  let N := ratQ.add (ratQ.add (ratQ.mul (x ⟨0, by decide⟩) (x ⟨0, by decide⟩))
                              (ratQ.mul (x ⟨1, by decide⟩) (x ⟨1, by decide⟩)))
                    (ratQ.add (ratQ.mul (x ⟨2, by decide⟩) (x ⟨2, by decide⟩))
                              (ratQ.mul (x ⟨3, by decide⟩) (x ⟨3, by decide⟩)))
  have hN : N ≠ ratQ.zero := by
    intro h0
    obtain ⟨h00, h01, h02, h03⟩ := ratQ_sum_four_sq_eq_zero _ _ _ _ h0
    apply hx; funext k
    rcases k with ⟨v, hv⟩
    match v with
    | 0 => exact h00
    | 1 => exact h01
    | 2 => exact h02
    | 3 => exact h03
  refine ⟨vecSmul ratQ (ratQ.inv N) (hamConj x), ?_, ?_⟩
  · rw [hamAlg.mul_smul_right, hamMul_conj_eq, vecSmul_smul, ratQ.mul_comm,
        ratQ.mul_inv_cancel N hN]
    funext k; simp only [vecSmul, ratQ.one_mul]
  · have hleft : hamAlg.mul (hamConj x) x = vecSmul ratQ N hamAlg.one := by
      have h1 := hamMul_conj_eq (hamConj x)
      rw [hamConj_invol] at h1
      have hsq : ∀ a : ratQ.Carrier, ratQ.mul (ratQ.neg a) (ratQ.neg a) = ratQ.mul a a := fun a => by
        rw [k_neg_mul_neg]
      simp only [hamConj, show ¬(1 : Nat) = 0 by decide,
                 show ¬(2 : Nat) = 0 by decide, show ¬(3 : Nat) = 0 by decide, ↓reduceIte, hsq] at h1
      exact h1
    rw [hamAlg.mul_smul_left, hleft, vecSmul_smul, ratQ.mul_comm,
        ratQ.mul_inv_cancel N hN]
    funext k; simp only [vecSmul, ratQ.one_mul]

private lemma hamAlg_noZeroDiv :
    ∀ x y : Fin 4 → ratQ.Carrier, hamAlg.mul x y = vecZero ratQ 4 →
      x = vecZero ratQ 4 ∨ y = vecZero ratQ 4 := by
  intro x y hxy
  by_cases hx : x = vecZero ratQ 4
  · exact Or.inl hx
  · right
    obtain ⟨xi, _, hxi⟩ := hamAlg_div x hx
    calc y = hamAlg.mul hamAlg.one y := (hamAlg.one_mul y).symm
      _ = hamAlg.mul (hamAlg.mul xi x) y := by rw [hxi]
      _ = hamAlg.mul xi (hamAlg.mul x y) := hamAlg.mul_assoc xi x y
      _ = hamAlg.mul xi (vecZero ratQ 4) := by rw [hxy]
      _ = vecZero ratQ 4 := alg_mul_zero_right ratQ hamAlg xi

private lemma hamAlg_central : IsCentral ratQ 4 hamAlg := by
  intro z hz
  have h1 := hz (stdBasis ratQ ⟨1, by decide⟩)
  have h2 := hz (stdBasis ratQ ⟨2, by decide⟩)
  have h2_cancel : ∀ a : ratQ.Carrier, a = ratQ.neg a → a = ratQ.zero := fun a ha => by
    have hsum : ratQ.mul (ratQ.add ratQ.one ratQ.one) a = ratQ.zero := by
      rw [k_right_distrib, ratQ.one_mul]
      rw [show ratQ.add a a = ratQ.add (ratQ.neg a) a from congrArg (fun x => ratQ.add x a) ha]
      exact k_neg_add_cancel ratQ a
    exact Classical.byContradiction (fun ha0 => k_mul_ne_zero ratQ ratQ_two_ne_zero ha0 hsum)
  have hz2 : z ⟨2, by decide⟩ = ratQ.zero := by
    have hc := congrFun h1 ⟨3, by decide⟩
    have hL : hamAlg.mul z (stdBasis ratQ ⟨1, by decide⟩) ⟨3, by decide⟩ =
              ratQ.neg (z ⟨2, by decide⟩) := by
      show kSum ratQ (fun i => kSum ratQ (fun j =>
        ratQ.mul (ratQ.mul (z i) (stdBasis ratQ ⟨1, by decide⟩ j)) (hamBasisMul i j ⟨3, by decide⟩))) = _
      simp only [kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
                 Fin.mk.injEq, Bool.false_eq_true, show ¬(0 : Nat) = 1 by decide, show ¬(2 : Nat) = 1 by decide,
                 show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 0 by decide,
                 show ¬(3 : Nat) = 2 by decide, ↓reduceIte,
                 k_mul_zero, k_zero_mul, k_mul_one, ratQ.zero_add, k_add_zero,
                 k_mul_neg, ratQ.one_mul]
    have hR : hamAlg.mul (stdBasis ratQ ⟨1, by decide⟩) z ⟨3, by decide⟩ =
              z ⟨2, by decide⟩ := by
      show kSum ratQ (fun i => kSum ratQ (fun j =>
        ratQ.mul (ratQ.mul (stdBasis ratQ ⟨1, by decide⟩ i) (z j)) (hamBasisMul i j ⟨3, by decide⟩))) = _
      simp only [kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
                 Fin.mk.injEq, Bool.false_eq_true, show ¬(0 : Nat) = 1 by decide, show ¬(2 : Nat) = 1 by decide,
                 show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 0 by decide,
                 show ¬(3 : Nat) = 2 by decide, ↓reduceIte,
                 k_mul_zero, k_zero_mul, k_mul_one, ratQ.zero_add, k_add_zero,
                 ratQ.one_mul]
    rw [hL, hR] at hc
    exact h2_cancel _ hc.symm
  have hz3 : z ⟨3, by decide⟩ = ratQ.zero := by
    have hc := congrFun h1 ⟨2, by decide⟩
    have hL : hamAlg.mul z (stdBasis ratQ ⟨1, by decide⟩) ⟨2, by decide⟩ =
              z ⟨3, by decide⟩ := by
      show kSum ratQ (fun i => kSum ratQ (fun j =>
        ratQ.mul (ratQ.mul (z i) (stdBasis ratQ ⟨1, by decide⟩ j)) (hamBasisMul i j ⟨2, by decide⟩))) = _
      simp only [kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
                 Fin.mk.injEq, Bool.false_eq_true, show ¬(0 : Nat) = 1 by decide, show ¬(2 : Nat) = 1 by decide,
                 show ¬(3 : Nat) = 1 by decide, show ¬(2 : Nat) = 0 by decide,
                 show ¬(2 : Nat) = 3 by decide, ↓reduceIte,
                 k_mul_zero, k_zero_mul, k_mul_one, ratQ.zero_add, k_add_zero,
                 ratQ.one_mul]
    have hR : hamAlg.mul (stdBasis ratQ ⟨1, by decide⟩) z ⟨2, by decide⟩ =
              ratQ.neg (z ⟨3, by decide⟩) := by
      show kSum ratQ (fun i => kSum ratQ (fun j =>
        ratQ.mul (ratQ.mul (stdBasis ratQ ⟨1, by decide⟩ i) (z j)) (hamBasisMul i j ⟨2, by decide⟩))) = _
      simp only [kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
                 Fin.mk.injEq, Bool.false_eq_true, show ¬(0 : Nat) = 1 by decide, show ¬(2 : Nat) = 1 by decide,
                 show ¬(3 : Nat) = 1 by decide, show ¬(2 : Nat) = 0 by decide,
                 show ¬(2 : Nat) = 3 by decide, ↓reduceIte,
                 k_mul_zero, k_zero_mul, k_mul_one, ratQ.zero_add, k_add_zero,
                 k_mul_neg, ratQ.one_mul]
    rw [hL, hR] at hc
    exact h2_cancel _ hc
  have hz1 : z ⟨1, by decide⟩ = ratQ.zero := by
    have hc := congrFun h2 ⟨3, by decide⟩
    have hL : hamAlg.mul z (stdBasis ratQ ⟨2, by decide⟩) ⟨3, by decide⟩ =
              z ⟨1, by decide⟩ := by
      show kSum ratQ (fun i => kSum ratQ (fun j =>
        ratQ.mul (ratQ.mul (z i) (stdBasis ratQ ⟨2, by decide⟩ j)) (hamBasisMul i j ⟨3, by decide⟩))) = _
      simp only [kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
                 Fin.mk.injEq, Bool.false_eq_true, show ¬(0 : Nat) = 2 by decide, show ¬(1 : Nat) = 2 by decide,
                 show ¬(3 : Nat) = 2 by decide, show ¬(3 : Nat) = 0 by decide,
                 show ¬(3 : Nat) = 1 by decide, ↓reduceIte,
                 k_mul_zero, k_zero_mul, k_mul_one, ratQ.zero_add, k_add_zero,
                 ratQ.one_mul]
    have hR : hamAlg.mul (stdBasis ratQ ⟨2, by decide⟩) z ⟨3, by decide⟩ =
              ratQ.neg (z ⟨1, by decide⟩) := by
      show kSum ratQ (fun i => kSum ratQ (fun j =>
        ratQ.mul (ratQ.mul (stdBasis ratQ ⟨2, by decide⟩ i) (z j)) (hamBasisMul i j ⟨3, by decide⟩))) = _
      simp only [kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
                 Fin.mk.injEq, Bool.false_eq_true, show ¬(0 : Nat) = 2 by decide, show ¬(1 : Nat) = 2 by decide,
                 show ¬(3 : Nat) = 2 by decide, show ¬(3 : Nat) = 0 by decide,
                 show ¬(3 : Nat) = 1 by decide, ↓reduceIte,
                 k_mul_zero, k_zero_mul, k_mul_one, ratQ.zero_add, k_add_zero,
                 k_mul_neg, ratQ.one_mul]
    rw [hL, hR] at hc
    exact h2_cancel _ hc
  refine ⟨z ⟨0, by decide⟩, ?_⟩
  funext k
  rcases k with ⟨v, hv⟩
  match v with
  | 0 => simp only [hamAlg, vecSmul, stdBasis, ↓reduceIte, k_mul_one]
  | 1 => simp only [hamAlg, vecSmul, stdBasis, Fin.mk.injEq, show ¬(1 : Nat) = 0 by decide, ↓reduceIte, k_mul_zero, hz1]
  | 2 => simp only [hamAlg, vecSmul, stdBasis, Fin.mk.injEq, show ¬(2 : Nat) = 0 by decide, ↓reduceIte, k_mul_zero, hz2]
  | 3 => simp only [hamAlg, vecSmul, stdBasis, Fin.mk.injEq, show ¬(3 : Nat) = 0 by decide, ↓reduceIte, k_mul_zero, hz3]

private def hamSympInv : SympInv ratQ 1 hamAlg where
  sigma := hamConj
  sigma_add := hamConj_add
  sigma_smul := hamConj_smul
  sigma_mul := hamConj_mul
  sigma_invol := hamConj_invol
  symBasis := fun _ => stdBasis ratQ ⟨0, by decide⟩
  skewBasis := fun j => stdBasis ratQ ⟨j.val + 1, by have := j.isLt; omega⟩
  symBasis_sym := fun _ => by
    funext k; simp only [hamConj, stdBasis]
    split
    · rfl
    · rename_i h0
      have hne : k ≠ ⟨0, by decide⟩ := fun h => h0 (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, k_neg_zero]
  skewBasis_skew := fun j => by
    funext k; simp only [hamConj, vecNeg, stdBasis]
    split
    · rename_i h0
      have hne : k ≠ ⟨j.val + 1, by have := j.isLt; omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [hne, ↓reduceIte, k_neg_zero]
    · rfl
  sym_skew_indep := fun c e hce => by
    have hcoord : ∀ idx : Fin 4,
        vecAdd ratQ (linComb ratQ (fun _ : Fin 1 => stdBasis ratQ ⟨0, by decide⟩) c)
                    (linComb ratQ (fun j : Fin 3 => stdBasis ratQ ⟨j.val + 1, by have := j.isLt; omega⟩) e) idx =
        ratQ.zero := fun idx => congrFun hce idx
    have hsum1 : ∀ f : Fin 1 → ratQ.Carrier, kSum ratQ f = f ⟨0, by decide⟩ := fun f => by
      simp only [kSum, ratQ.zero_add]; rfl
    have hsum3 : ∀ f : Fin 3 → ratQ.Carrier,
        kSum ratQ f = ratQ.add (ratQ.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩) := fun f => by
      simp only [kSum, ratQ.zero_add]; rfl
    constructor
    · intro i
      have hi : i = ⟨0, by decide⟩ := by rcases i with ⟨v, hv⟩; match v with | 0 => rfl
      subst hi
      have h0 := hcoord ⟨0, by decide⟩
      simp only [vecAdd, linComb, hsum1, hsum3, stdBasis, Fin.mk.injEq,
                 show ¬(0 : Nat) = 1 by decide, show ¬(0 : Nat) = 2 by decide,
                 show ¬(0 : Nat) = 3 by decide, ↓reduceIte,
                 k_mul_one, k_mul_zero, ratQ.zero_add, k_add_zero] at h0
      exact h0
    · intro j
      rcases j with ⟨v, hv⟩
      match v with
      | 0 =>
        have h1 := hcoord ⟨1, by decide⟩
        simp only [vecAdd, linComb, hsum1, hsum3, stdBasis, Fin.mk.injEq,
                   show ¬(1 : Nat) = 0 by decide, show ¬(1 : Nat) = 2 by decide,
                   show ¬(1 : Nat) = 3 by decide, ↓reduceIte,
                   k_mul_one, k_mul_zero, ratQ.zero_add, k_add_zero] at h1
        exact h1
      | 1 =>
        have h2 := hcoord ⟨2, by decide⟩
        simp only [vecAdd, linComb, hsum1, hsum3, stdBasis, Fin.mk.injEq,
                   show ¬(2 : Nat) = 0 by decide, show ¬(2 : Nat) = 1 by decide,
                   show ¬(2 : Nat) = 3 by decide, ↓reduceIte,
                   k_mul_one, k_mul_zero, ratQ.zero_add, k_add_zero] at h2
        exact h2
      | 2 =>
        have h3 := hcoord ⟨3, by decide⟩
        simp only [vecAdd, linComb, hsum1, hsum3, stdBasis, Fin.mk.injEq,
                   show ¬(3 : Nat) = 0 by decide, show ¬(3 : Nat) = 1 by decide,
                   show ¬(3 : Nat) = 2 by decide, ↓reduceIte,
                   k_mul_one, k_mul_zero, ratQ.zero_add] at h3
        exact h3

private lemma part4_proof : RealizesAnisoC ratQ 1 (titsIndexC_aniso 1) :=
  ⟨rfl, hamAlg, hamAlg_central, hamAlg_div, ⟨hamSympInv⟩⟩

/-! ## Section 4: Polynomial ring `K[t]` and rational function field `K(t)` -/

private def pCoeff (K : FieldS) (p : List K.Carrier) (n : Nat) : K.Carrier :=
  match p, n with
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: ps, n + 1 => pCoeff K ps n

private def pEq (K : FieldS) (p q : List K.Carrier) : Prop :=
  ∀ n, pCoeff K p n = pCoeff K q n

private def pIsZero (K : FieldS) (p : List K.Carrier) : Prop :=
  ∀ n, pCoeff K p n = K.zero

private def pAdd (K : FieldS) : List K.Carrier → List K.Carrier → List K.Carrier
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => K.add a b :: pAdd K ps qs

private def pNeg (K : FieldS) (p : List K.Carrier) : List K.Carrier :=
  p.map K.neg

private def pScale (K : FieldS) (c : K.Carrier) (p : List K.Carrier) : List K.Carrier :=
  p.map (K.mul c)

private def pMul (K : FieldS) : List K.Carrier → List K.Carrier → List K.Carrier
  | [], _ => []
  | a :: ps, q => pAdd K (pScale K a q) (K.zero :: pMul K ps q)

private lemma pCoeff_pAdd (K : FieldS) (p q : List K.Carrier) (n : Nat) :
    pCoeff K (pAdd K p q) n = K.add (pCoeff K p n) (pCoeff K q n) := by
  induction p generalizing q n with
  | nil =>
    cases q <;> cases n <;> simp only [pAdd, pCoeff, K.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => cases n <;> simp only [pAdd, pCoeff, k_add_zero]
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ m => exact ih qs m

private lemma pCoeff_pNeg (K : FieldS) (p : List K.Carrier) (n : Nat) :
    pCoeff K (pNeg K p) n = K.neg (pCoeff K p n) := by
  induction p generalizing n with
  | nil => simp only [pNeg, List.map, pCoeff, k_neg_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma pCoeff_pScale (K : FieldS) (c : K.Carrier) (p : List K.Carrier) (n : Nat) :
    pCoeff K (pScale K c p) n = K.mul c (pCoeff K p n) := by
  induction p generalizing n with
  | nil => simp only [pScale, List.map, pCoeff, k_mul_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma kSum_succ_first (K : FieldS) {n : Nat} (f : Fin (n + 1) → K.Carrier) :
    kSum K f = K.add (f ⟨0, Nat.zero_lt_succ n⟩) (kSum K (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction n with
  | zero =>
    simp only [kSum, K.zero_add, k_add_zero]
    rfl
  | succ m ih =>
    change K.add (kSum K (fun i => f i.castSucc)) (f (Fin.last (m + 1))) = _
    rw [ih (fun i => f i.castSucc), K.add_assoc]
    congr 1

private lemma kSum_rev (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) :
    kSum K f = kSum K (fun i : Fin n => f ⟨n - 1 - i.val, by have := i.isLt; omega⟩) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.add_sub_cancel]
    rw [kSum_succ_first K (fun i : Fin (m + 1) => f ⟨m - i.val, by have := i.isLt; omega⟩)]
    simp only [kSum]
    have hfirst : f ⟨m - 0, by omega⟩ = f (Fin.last m) := by congr 1
    rw [hfirst, K.add_comm]
    congr 1
    rw [ih (fun i : Fin m => f i.castSucc)]
    apply kSum_congr K; intro i
    congr 1; ext; simp only [Fin.val_castSucc]; omega

private def pConv (K : FieldS) (f g : Nat → K.Carrier) (n : Nat) : K.Carrier :=
  kSum K (fun i : Fin (n + 1) => K.mul (f i.val) (g (n - i.val)))

private lemma pCoeff_pMul (K : FieldS) (p q : List K.Carrier) (n : Nat) :
    pCoeff K (pMul K p q) n = pConv K (pCoeff K p) (pCoeff K q) n := by
  induction p generalizing n with
  | nil =>
    have hz : kSum K (fun i : Fin (n + 1) => K.mul (pCoeff K [] i.val) (pCoeff K q (n - i.val))) = K.zero := by
      rw [← kSum_zero K]; apply kSum_congr K; intro i; exact k_zero_mul K _
    exact hz.symm
  | cons a ps ih =>
    rw [pMul, pCoeff_pAdd, pCoeff_pScale]
    cases n with
    | zero =>
      simp only [pCoeff, k_add_zero, pConv, kSum, K.zero_add]
      rfl
    | succ m =>
      simp only [pCoeff]
      rw [ih m]
      simp only [pConv]
      conv => rhs; rw [kSum_succ_first K]
      congr 1
      apply kSum_congr K; intro i
      simp only [pCoeff, Nat.succ_sub_succ]

private lemma pEq_refl (K : FieldS) (p : List K.Carrier) : pEq K p p := fun _ => rfl
private lemma pEq_symm (K : FieldS) {p q : List K.Carrier} (h : pEq K p q) : pEq K q p :=
  fun n => (h n).symm
private lemma pEq_trans (K : FieldS) {p q r : List K.Carrier}
    (h1 : pEq K p q) (h2 : pEq K q r) : pEq K p r :=
  fun n => (h1 n).trans (h2 n)

private lemma pAdd_congr (K : FieldS) {p1 p2 q1 q2 : List K.Carrier}
    (hp : pEq K p1 p2) (hq : pEq K q1 q2) : pEq K (pAdd K p1 q1) (pAdd K p2 q2) := fun n => by
  rw [pCoeff_pAdd, pCoeff_pAdd, hp n, hq n]

private lemma pMul_congr (K : FieldS) {p1 p2 q1 q2 : List K.Carrier}
    (hp : pEq K p1 p2) (hq : pEq K q1 q2) : pEq K (pMul K p1 q1) (pMul K p2 q2) := fun n => by
  rw [pCoeff_pMul, pCoeff_pMul]
  apply kSum_congr K; intro i
  rw [hp i.val, hq (n - i.val)]

private lemma pAdd_assoc (K : FieldS) (p q r : List K.Carrier) :
    pEq K (pAdd K (pAdd K p q) r) (pAdd K p (pAdd K q r)) := fun n => by
  simp only [pCoeff_pAdd, K.add_assoc]

private lemma pAdd_comm (K : FieldS) (p q : List K.Carrier) :
    pEq K (pAdd K p q) (pAdd K q p) := fun n => by
  simp only [pCoeff_pAdd, K.add_comm]

private lemma pMul_comm (K : FieldS) (p q : List K.Carrier) :
    pEq K (pMul K p q) (pMul K q p) := fun n => by
  rw [pCoeff_pMul, pCoeff_pMul]
  simp only [pConv]
  rw [kSum_rev K]
  apply kSum_congr K; intro i
  have hi : n - (n - i.val) = i.val := by have := i.isLt; omega
  have h1 : n + 1 - 1 - i.val = n - i.val := by omega
  simp only [h1, hi]
  exact K.mul_comm _ _

private lemma pOne_mul (K : FieldS) (p : List K.Carrier) :
    pEq K (pMul K [K.one] p) p := fun n => by
  rw [pMul, pCoeff_pAdd, pCoeff_pScale, K.one_mul]
  cases n with
  | zero => simp only [pCoeff, k_add_zero]
  | succ m => simp only [pMul, pCoeff, k_add_zero]

private lemma pLeft_distrib (K : FieldS) (p q r : List K.Carrier) :
    pEq K (pMul K p (pAdd K q r)) (pAdd K (pMul K p q) (pMul K p r)) := fun n => by
  rw [pCoeff_pMul, pCoeff_pAdd, pCoeff_pMul, pCoeff_pMul]
  simp only [pConv, ← kSum_add]
  apply kSum_congr K; intro i
  rw [pCoeff_pAdd, K.left_distrib]

private lemma pRight_distrib (K : FieldS) (p q r : List K.Carrier) :
    pEq K (pMul K (pAdd K p q) r) (pAdd K (pMul K p r) (pMul K q r)) :=
  pEq_trans K (pMul_comm K _ _)
    (pEq_trans K (pLeft_distrib K r p q)
      (pAdd_congr K (pMul_comm K r p) (pMul_comm K r q)))

private lemma pMul_assoc (K : FieldS) (p q r : List K.Carrier) :
    pEq K (pMul K (pMul K p q) r) (pMul K p (pMul K q r)) := by
  induction p with
  | nil => intro n; simp only [pMul]
  | cons a ps ih =>
    have hscale : pEq K (pMul K (pScale K a q) r) (pScale K a (pMul K q r)) := fun n => by
      rw [pCoeff_pMul, pCoeff_pScale, pCoeff_pMul]
      simp only [pConv, ← kSum_mul_left]
      apply kSum_congr K; intro i
      rw [pCoeff_pScale, K.mul_assoc]
    have hshift : ∀ u, pEq K (pMul K (K.zero :: u) r) (K.zero :: pMul K u r) := fun u n => by
      rw [pMul, pCoeff_pAdd, pCoeff_pScale, k_zero_mul, K.zero_add]
    exact pEq_trans K (pRight_distrib K _ _ r)
      (pAdd_congr K hscale
        (pEq_trans K (hshift _) (fun n => by
          cases n with
          | zero => rfl
          | succ m => exact ih m)))

/-- Existence of a minimum witness for any satisfiable predicate on `Nat`. -/
private lemma exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hpk⟩ := hlt
      exact ih k hkn hpk
    · exact ⟨n, hn, fun k hkn hpk => hlt ⟨k, hkn, hpk⟩⟩

/-- `K[t]` is an integral domain: product of two nonzero polynomials is nonzero. -/
private lemma pMul_ne_zero (K : FieldS) {p q : List K.Carrier}
    (hp : ¬ pIsZero K p) (hq : ¬ pIsZero K q) : ¬ pIsZero K (pMul K p q) := by
  have hep : ∃ n, pCoeff K p n ≠ K.zero :=
    Classical.byContradiction (fun h => hp (fun n => Classical.byContradiction (fun hn => h ⟨n, hn⟩)))
  have heq : ∃ n, pCoeff K q n ≠ K.zero :=
    Classical.byContradiction (fun h => hq (fun n => Classical.byContradiction (fun hn => h ⟨n, hn⟩)))
  obtain ⟨r, hr, hr_min⟩ := exists_min_nat (fun n => pCoeff K p n ≠ K.zero) hep
  obtain ⟨s, hs, hs_min⟩ := exists_min_nat (fun n => pCoeff K q n ≠ K.zero) heq
  intro hzero
  have hval := hzero (r + s)
  rw [pCoeff_pMul] at hval
  simp only [pConv] at hval
  rw [kSum_single K _ ⟨r, by omega⟩] at hval
  · have hsub : r + s - r = s := by omega
    rw [hsub] at hval
    exact k_mul_ne_zero K hr hs hval
  · intro i hi
    have hne : i.val ≠ r := fun h => hi (Fin.ext h)
    by_cases hlt : i.val < r
    · have hp0 : pCoeff K p i.val = K.zero :=
        Classical.byContradiction (fun h => hr_min i.val hlt h)
      rw [hp0, k_zero_mul]
    · have hlt2 : r + s - i.val < s := by omega
      have hq0 : pCoeff K q (r + s - i.val) = K.zero :=
        Classical.byContradiction (fun h => hs_min (r + s - i.val) hlt2 h)
      rw [hq0, k_mul_zero]

private lemma pMul_eq_zero_cancel (K : FieldS) {p q r : List K.Carrier}
    (hr : ¬ pIsZero K r) (h : pEq K (pMul K p r) (pMul K q r)) : pEq K p q := by
  have hdiff : pIsZero K (pMul K (pAdd K p (pNeg K q)) r) := fun n => by
    have h1 := pRight_distrib K p (pNeg K q) r n
    rw [h1, pCoeff_pAdd, h n]
    have hneg : pEq K (pMul K (pNeg K q) r) (pNeg K (pMul K q r)) := fun m => by
      rw [pCoeff_pMul, pCoeff_pNeg, pCoeff_pMul]
      simp only [pConv, ← kSum_neg]
      apply kSum_congr K; intro i
      rw [pCoeff_pNeg, k_neg_mul]
    rw [hneg n, pCoeff_pNeg, K.add_neg_cancel]
  have hpq0 : pIsZero K (pAdd K p (pNeg K q)) :=
    Classical.byContradiction (fun hnz => pMul_ne_zero K hnz hr hdiff)
  intro n
  have hn := hpq0 n
  rw [pCoeff_pAdd, pCoeff_pNeg] at hn
  exact (k_sub_eq_zero_iff K _ _).mp hn

private lemma pOne_ne_zero (K : FieldS) : ¬ pIsZero K [K.one] := fun h =>
  K.zero_ne_one (h 0).symm

/-- Raw fraction `num / den` in `K(t)` with `den ≠ 0`. -/
private structure RFPair (K : FieldS) where
  num : List K.Carrier
  den : List K.Carrier
  den_nz : ¬ pIsZero K den

private def rfRel (K : FieldS) (a b : RFPair K) : Prop :=
  pEq K (pMul K a.num b.den) (pMul K b.num a.den)

private def rfSetoid (K : FieldS) : Setoid (RFPair K) where
  r := rfRel K
  iseqv := {
    refl := fun _ => pEq_refl K _
    symm := fun h => pEq_symm K h
    trans := fun {a b c} hab hbc => by
      have h1 : pEq K (pMul K (pMul K a.num b.den) c.den) (pMul K (pMul K b.num a.den) c.den) :=
        pMul_congr K hab (pEq_refl K _)
      have h2 : pEq K (pMul K (pMul K b.num c.den) a.den) (pMul K (pMul K c.num b.den) a.den) :=
        pMul_congr K hbc (pEq_refl K _)
      have hswap : ∀ x y z, pEq K (pMul K (pMul K x y) z) (pMul K (pMul K x z) y) := fun x y z =>
        pEq_trans K (pMul_assoc K x y z)
          (pEq_trans K (pMul_congr K (pEq_refl K x) (pMul_comm K y z))
            (pEq_symm K (pMul_assoc K x z y)))
      have h3 : pEq K (pMul K (pMul K a.num c.den) b.den) (pMul K (pMul K c.num a.den) b.den) :=
        pEq_trans K (hswap a.num c.den b.den)
          (pEq_trans K h1
            (pEq_trans K (hswap b.num a.den c.den)
              (pEq_trans K h2 (hswap c.num b.den a.den))))
      exact pMul_eq_zero_cancel K b.den_nz h3
  }

private def RFCarrier (K : FieldS) : Type := Quotient (rfSetoid K)

private lemma pSwap4 (K : FieldS) (a b c d : List K.Carrier) :
    pEq K (pMul K (pMul K a b) (pMul K c d)) (pMul K (pMul K a c) (pMul K b d)) := by
  refine pEq_trans K (pMul_assoc K a b (pMul K c d)) ?_
  refine pEq_trans K (pMul_congr K (pEq_refl K a) (pEq_symm K (pMul_assoc K b c d))) ?_
  refine pEq_trans K (pMul_congr K (pEq_refl K a) (pMul_congr K (pMul_comm K b c) (pEq_refl K d))) ?_
  refine pEq_trans K (pMul_congr K (pEq_refl K a) (pMul_assoc K c b d)) ?_
  exact pEq_symm K (pMul_assoc K a c (pMul K b d))

private def rfAdd (K : FieldS) : RFCarrier K → RFCarrier K → RFCarrier K :=
  Quotient.lift₂
    (fun a b => Quotient.mk (rfSetoid K)
      ⟨pAdd K (pMul K a.num b.den) (pMul K b.num a.den),
       pMul K a.den b.den, pMul_ne_zero K a.den_nz b.den_nz⟩)
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (by
      show pEq K (pMul K (pAdd K (pMul K a1.num b1.den) (pMul K b1.num a1.den)) (pMul K a2.den b2.den))
                 (pMul K (pAdd K (pMul K a2.num b2.den) (pMul K b2.num a2.den)) (pMul K a1.den b1.den))
      refine pEq_trans K (pRight_distrib K _ _ _) ?_
      refine pEq_trans K ?_ (pEq_symm K (pRight_distrib K _ _ _))
      apply pAdd_congr K
      · exact pEq_trans K (pSwap4 K a1.num b1.den a2.den b2.den)
          (pEq_trans K (pMul_congr K ha (pMul_comm K b1.den b2.den))
            (pEq_symm K (pSwap4 K a2.num b2.den a1.den b1.den)))
      · exact pEq_trans K (pMul_congr K (pEq_refl K _) (pMul_comm K a2.den b2.den))
          (pEq_trans K (pSwap4 K b1.num a1.den b2.den a2.den)
            (pEq_trans K (pMul_congr K hb (pMul_comm K a1.den a2.den))
              (pEq_trans K (pEq_symm K (pSwap4 K b2.num a2.den b1.den a1.den))
                (pMul_congr K (pEq_refl K _) (pMul_comm K b1.den a1.den)))))))

private def rfNeg (K : FieldS) : RFCarrier K → RFCarrier K :=
  Quotient.lift
    (fun a => Quotient.mk (rfSetoid K) ⟨pNeg K a.num, a.den, a.den_nz⟩)
    (fun a b hab => Quotient.sound (by
      show pEq K (pMul K (pNeg K a.num) b.den) (pMul K (pNeg K b.num) a.den)
      intro n
      rw [pCoeff_pMul, pCoeff_pMul]
      have hneg : ∀ p q, pConv K (pCoeff K (pNeg K p)) (pCoeff K q) n =
                         K.neg (pConv K (pCoeff K p) (pCoeff K q) n) := fun p q => by
        simp only [pConv, ← kSum_neg]
        apply kSum_congr K; intro i; rw [pCoeff_pNeg, k_neg_mul]
      rw [hneg, hneg, ← pCoeff_pMul, ← pCoeff_pMul, hab n]))

private def rfMul (K : FieldS) : RFCarrier K → RFCarrier K → RFCarrier K :=
  Quotient.lift₂
    (fun a b => Quotient.mk (rfSetoid K)
      ⟨pMul K a.num b.num, pMul K a.den b.den, pMul_ne_zero K a.den_nz b.den_nz⟩)
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (by
      show pEq K (pMul K (pMul K a1.num b1.num) (pMul K a2.den b2.den))
                 (pMul K (pMul K a2.num b2.num) (pMul K a1.den b1.den))
      exact pEq_trans K (pSwap4 K a1.num b1.num a2.den b2.den)
        (pEq_trans K (pMul_congr K ha hb)
          (pEq_symm K (pSwap4 K a2.num b2.num a1.den b1.den)))))

private noncomputable def rfInv (K : FieldS) : RFCarrier K → RFCarrier K :=
  letI := Classical.propDecidable
  Quotient.lift
    (fun a =>
      if h : pIsZero K a.num then
        Quotient.mk (rfSetoid K) ⟨[], [K.one], pOne_ne_zero K⟩
      else
        Quotient.mk (rfSetoid K) ⟨a.den, a.num, h⟩)
    (fun a b hab => by
      have h0 : pIsZero K a.num ↔ pIsZero K b.num := by
        constructor
        · intro ha0
          have hmul : pIsZero K (pMul K b.num a.den) := fun n => by
            rw [← hab n, pCoeff_pMul]; simp only [pConv]
            rw [← kSum_zero K]; apply kSum_congr K; intro i
            rw [ha0 i.val, k_zero_mul]
          exact Classical.byContradiction (fun hbnz => pMul_ne_zero K hbnz a.den_nz hmul)
        · intro hb0
          have hmul : pIsZero K (pMul K a.num b.den) := fun n => by
            rw [hab n, pCoeff_pMul]; simp only [pConv]
            rw [← kSum_zero K]; apply kSum_congr K; intro i
            rw [hb0 i.val, k_zero_mul]
          exact Classical.byContradiction (fun hanz => pMul_ne_zero K hanz b.den_nz hmul)
      by_cases ha : pIsZero K a.num
      · have hb : pIsZero K b.num := h0.mp ha
        simp only [ha, hb, ↓reduceDIte]; rfl
      · have hb : ¬ pIsZero K b.num := fun h => ha (h0.mpr h)
        simp only [ha, hb, ↓reduceDIte]
        apply Quotient.sound
        show pEq K (pMul K a.den b.num) (pMul K b.den a.num)
        exact pEq_trans K (pMul_comm K a.den b.num)
          (pEq_trans K (pEq_symm K hab) (pMul_comm K a.num b.den)))

/-- The rational function field `K(t)` as a `FieldS`. -/
private noncomputable def ratFunc (K : FieldS) : FieldS where
  Carrier := RFCarrier K
  zero := Quotient.mk (rfSetoid K) ⟨[], [K.one], pOne_ne_zero K⟩
  one := Quotient.mk (rfSetoid K) ⟨[K.one], [K.one], pOne_ne_zero K⟩
  add := rfAdd K
  neg := rfNeg K
  mul := rfMul K
  inv := rfInv K
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    show pEq K
      (pMul K (pAdd K (pMul K (pAdd K (pMul K a.num b.den) (pMul K b.num a.den)) c.den)
                      (pMul K c.num (pMul K a.den b.den)))
              (pMul K a.den (pMul K b.den c.den)))
      (pMul K (pAdd K (pMul K a.num (pMul K b.den c.den))
                      (pMul K (pAdd K (pMul K b.num c.den) (pMul K c.num b.den)) a.den))
              (pMul K (pMul K a.den b.den) c.den))
    refine pMul_congr K ?_ (pEq_symm K (pMul_assoc K a.den b.den c.den))
    refine pEq_trans K (pAdd_congr K (pRight_distrib K _ _ c.den) (pEq_refl K _)) ?_
    refine pEq_trans K (pAdd_assoc K _ _ _) ?_
    refine pAdd_congr K (pMul_assoc K a.num b.den c.den) ?_
    refine pEq_trans K ?_ (pEq_symm K (pRight_distrib K _ _ a.den))
    apply pAdd_congr K
    · exact pEq_trans K (pMul_assoc K b.num a.den c.den)
        (pEq_trans K (pMul_congr K (pEq_refl K b.num) (pMul_comm K a.den c.den))
          (pEq_symm K (pMul_assoc K b.num c.den a.den)))
    · exact pEq_trans K (pEq_symm K (pMul_assoc K c.num a.den b.den))
        (pEq_trans K (pMul_assoc K c.num a.den b.den)
          (pEq_trans K (pMul_congr K (pEq_refl K c.num) (pMul_comm K a.den b.den))
            (pEq_symm K (pMul_assoc K c.num b.den a.den))))))
  zero_add := fun x => Quotient.inductionOn x (fun a => Quotient.sound (by
    show pEq K (pMul K (pAdd K (pMul K [] a.den) (pMul K a.num [K.one])) a.den)
               (pMul K a.num (pMul K [K.one] a.den))
    refine pEq_trans K (pMul_congr K (pAdd_congr K (pEq_refl K _) (pMul_comm K a.num [K.one])) (pEq_refl K _)) ?_
    exact pEq_trans K (pMul_congr K (pOne_mul K a.num) (pEq_refl K a.den))
      (pMul_congr K (pEq_refl K a.num) (pEq_symm K (pOne_mul K a.den)))))
  add_neg_cancel := fun x => Quotient.inductionOn x (fun a => Quotient.sound (by
    show pEq K (pMul K (pAdd K (pMul K a.num a.den) (pMul K (pNeg K a.num) a.den)) [K.one])
               (pMul K [] (pMul K a.den a.den))
    intro n
    rw [pMul_comm K _ [K.one] n, pOne_mul K _ n, pCoeff_pAdd, pCoeff_pMul, pCoeff_pMul]
    simp only [pMul, pCoeff, pConv, ← kSum_add]
    rw [← kSum_zero K]
    apply kSum_congr K; intro i
    rw [pCoeff_pNeg, k_neg_mul, K.add_neg_cancel]))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    show pEq K (pMul K (pAdd K (pMul K a.num b.den) (pMul K b.num a.den)) (pMul K b.den a.den))
               (pMul K (pAdd K (pMul K b.num a.den) (pMul K a.num b.den)) (pMul K a.den b.den))
    exact pMul_congr K (pAdd_comm K _ _) (pMul_comm K b.den a.den)))
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    show pEq K (pMul K (pMul K (pMul K a.num b.num) c.num) (pMul K a.den (pMul K b.den c.den)))
               (pMul K (pMul K a.num (pMul K b.num c.num)) (pMul K (pMul K a.den b.den) c.den))
    exact pMul_congr K (pMul_assoc K _ _ _) (pEq_symm K (pMul_assoc K _ _ _))))
  one_mul := fun x => Quotient.inductionOn x (fun a => Quotient.sound (by
    show pEq K (pMul K (pMul K [K.one] a.num) a.den) (pMul K a.num (pMul K [K.one] a.den))
    exact pMul_congr K (pOne_mul K a.num) (pEq_symm K (pOne_mul K a.den))))
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    show pEq K (pMul K (pMul K a.num b.num) (pMul K b.den a.den))
               (pMul K (pMul K b.num a.num) (pMul K a.den b.den))
    exact pMul_congr K (pMul_comm K _ _) (pMul_comm K _ _)))
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    show pEq K
      (pMul K (pMul K a.num (pAdd K (pMul K b.num c.den) (pMul K c.num b.den)))
              (pMul K (pMul K a.den b.den) (pMul K a.den c.den)))
      (pMul K (pAdd K (pMul K (pMul K a.num b.num) (pMul K a.den c.den))
                      (pMul K (pMul K a.num c.num) (pMul K a.den b.den)))
              (pMul K a.den (pMul K b.den c.den)))
    refine pEq_trans K (pMul_congr K (pLeft_distrib K _ _ _) (pEq_refl K _)) ?_
    refine pEq_trans K (pRight_distrib K _ _ _) ?_
    refine pEq_trans K ?_ (pEq_symm K (pRight_distrib K _ _ _))
    apply pAdd_congr K
    · refine pEq_trans K (pMul_congr K (pEq_symm K (pMul_assoc K a.num b.num c.den)) (pEq_refl K _)) ?_
      refine pEq_trans K (pMul_assoc K (pMul K a.num b.num) c.den _) ?_
      refine pEq_trans K ?_ (pEq_symm K (pMul_assoc K (pMul K a.num b.num) (pMul K a.den c.den) _))
      apply pMul_congr K (pEq_refl K _)
      refine pEq_trans K (pMul_congr K (pEq_refl K c.den) (pMul_comm K (pMul K a.den b.den) (pMul K a.den c.den))) ?_
      refine pEq_trans K (pEq_symm K (pMul_assoc K c.den (pMul K a.den c.den) (pMul K a.den b.den))) ?_
      refine pEq_trans K (pMul_congr K (pMul_comm K c.den (pMul K a.den c.den)) (pEq_refl K _)) ?_
      refine pEq_trans K (pMul_assoc K (pMul K a.den c.den) c.den (pMul K a.den b.den)) ?_
      apply pMul_congr K (pEq_refl K _)
      exact pEq_trans K (pMul_comm K c.den (pMul K a.den b.den)) (pMul_assoc K a.den b.den c.den)
    · refine pEq_trans K (pMul_congr K (pEq_symm K (pMul_assoc K a.num c.num b.den)) (pEq_refl K _)) ?_
      refine pEq_trans K (pMul_assoc K (pMul K a.num c.num) b.den _) ?_
      refine pEq_trans K ?_ (pEq_symm K (pMul_assoc K (pMul K a.num c.num) (pMul K a.den b.den) _))
      apply pMul_congr K (pEq_refl K _)
      refine pEq_trans K (pEq_symm K (pMul_assoc K b.den (pMul K a.den b.den) (pMul K a.den c.den))) ?_
      refine pEq_trans K (pMul_congr K (pMul_comm K b.den (pMul K a.den b.den)) (pEq_refl K _)) ?_
      refine pEq_trans K (pMul_assoc K (pMul K a.den b.den) b.den (pMul K a.den c.den)) ?_
      apply pMul_congr K (pEq_refl K _)
      exact pEq_trans K (pEq_symm K (pMul_assoc K b.den a.den c.den))
        (pEq_trans K (pMul_congr K (pMul_comm K b.den a.den) (pEq_refl K c.den))
          (pMul_assoc K a.den b.den c.den))))
  zero_ne_one := fun h => by
    have hr : rfRel K ⟨[], [K.one], pOne_ne_zero K⟩ ⟨[K.one], [K.one], pOne_ne_zero K⟩ :=
      Quotient.exact h
    have h0 := hr 0
    have hL : pCoeff K (pMul K [] [K.one]) 0 = K.zero := rfl
    have hR : pCoeff K (pMul K [K.one] [K.one]) 0 = K.one := by
      rw [pOne_mul K [K.one] 0]; rfl
    rw [hL, hR] at h0
    exact K.zero_ne_one h0
  mul_inv_cancel := fun x => Quotient.inductionOn x (fun a ha => by
    have hnz : ¬ pIsZero K a.num := fun h0 => by
      apply ha; apply Quotient.sound
      show pEq K (pMul K a.num [K.one]) (pMul K [] a.den)
      intro n
      rw [pMul_comm K a.num [K.one] n, pOne_mul K a.num n, h0 n]; rfl
    let _ := Classical.propDecidable
    change rfMul K (Quotient.mk (rfSetoid K) a)
      (if h : pIsZero K a.num then Quotient.mk (rfSetoid K) ⟨[], [K.one], pOne_ne_zero K⟩
       else Quotient.mk (rfSetoid K) ⟨a.den, a.num, h⟩) =
      Quotient.mk (rfSetoid K) ⟨[K.one], [K.one], pOne_ne_zero K⟩
    simp only [hnz, ↓reduceDIte]
    apply Quotient.sound
    show pEq K (pMul K (pMul K a.num a.den) [K.one]) (pMul K [K.one] (pMul K a.den a.num))
    exact pEq_trans K (pMul_comm K _ [K.one])
      (pEq_trans K (pOne_mul K _)
        (pEq_trans K (pMul_comm K a.num a.den) (pEq_symm K (pOne_mul K _)))))

private def rfOfPoly (K : FieldS) (p : List K.Carrier) : (ratFunc K).Carrier :=
  Quotient.mk (rfSetoid K) ⟨p, [K.one], pOne_ne_zero K⟩

private def rfConst (K : FieldS) (c : K.Carrier) : (ratFunc K).Carrier :=
  rfOfPoly K [c]

private def rfT (K : FieldS) : (ratFunc K).Carrier :=
  rfOfPoly K [K.zero, K.one]

private lemma rfOfPoly_add (K : FieldS) (p q : List K.Carrier) :
    (ratFunc K).add (rfOfPoly K p) (rfOfPoly K q) = rfOfPoly K (pAdd K p q) := by
  apply Quotient.sound
  show pEq K (pMul K (pAdd K (pMul K p [K.one]) (pMul K q [K.one])) [K.one])
             (pMul K (pAdd K p q) (pMul K [K.one] [K.one]))
  have h1 : pEq K (pMul K p [K.one]) p := pEq_trans K (pMul_comm K _ _) (pOne_mul K p)
  have h2 : pEq K (pMul K q [K.one]) q := pEq_trans K (pMul_comm K _ _) (pOne_mul K q)
  have h3 : pEq K (pMul K [K.one] [K.one]) [K.one] := pOne_mul K [K.one]
  exact pMul_congr K (pAdd_congr K h1 h2) (pEq_symm K h3)

private lemma rfOfPoly_mul (K : FieldS) (p q : List K.Carrier) :
    (ratFunc K).mul (rfOfPoly K p) (rfOfPoly K q) = rfOfPoly K (pMul K p q) := by
  apply Quotient.sound
  show pEq K (pMul K (pMul K p q) [K.one]) (pMul K (pMul K p q) (pMul K [K.one] [K.one]))
  exact pMul_congr K (pEq_refl K _) (pEq_symm K (pOne_mul K [K.one]))

private lemma rfOfPoly_eq_zero_iff (K : FieldS) (p : List K.Carrier) :
    rfOfPoly K p = (ratFunc K).zero ↔ pIsZero K p := by
  constructor
  · intro h n
    have hr : pEq K (pMul K p [K.one]) (pMul K [] [K.one]) := Quotient.exact h
    have h1 := hr n
    rw [pMul_comm K p [K.one] n, pOne_mul K p n] at h1
    exact h1
  · intro hp
    apply Quotient.sound
    intro n
    rw [pMul_comm K p [K.one] n, pOne_mul K p n, hp n]; rfl

private lemma rfConst_add (K : FieldS) (a b : K.Carrier) :
    rfConst K (K.add a b) = (ratFunc K).add (rfConst K a) (rfConst K b) := by
  rw [rfConst, rfConst, rfConst, rfOfPoly_add]; rfl

private lemma rfConst_mul (K : FieldS) (a b : K.Carrier) :
    rfConst K (K.mul a b) = (ratFunc K).mul (rfConst K a) (rfConst K b) := by
  rw [rfConst, rfConst, rfConst, rfOfPoly_mul]
  apply Quotient.sound
  show pEq K (pMul K [K.mul a b] [K.one]) (pMul K (pMul K [a] [b]) [K.one])
  apply pMul_congr K _ (pEq_refl K _)
  intro n
  cases n with
  | zero => simp only [pMul, pScale, List.map, pAdd, pCoeff, k_add_zero]
  | succ m =>
    cases m with
    | zero => simp only [pMul, pScale, List.map, pAdd, pCoeff]
    | succ r => simp only [pMul, pScale, List.map, pAdd, pCoeff]

private lemma rfConst_zero (K : FieldS) : rfConst K K.zero = (ratFunc K).zero := by
  rw [rfConst, rfOfPoly_eq_zero_iff]
  intro n; cases n <;> rfl

private lemma rfConst_one (K : FieldS) : rfConst K K.one = (ratFunc K).one := rfl

private lemma rfConst_neg (K : FieldS) (a : K.Carrier) :
    rfConst K (K.neg a) = (ratFunc K).neg (rfConst K a) := by
  apply k_neg_unique (ratFunc K)
  rw [← rfConst_add, K.add_neg_cancel, rfConst_zero]

private lemma rfConst_inj (K : FieldS) {a b : K.Carrier} (h : rfConst K a = rfConst K b) : a = b := by
  have hr : pEq K (pMul K [a] [K.one]) (pMul K [b] [K.one]) := Quotient.exact h
  have h0 := hr 0
  rw [pMul_comm K [a] [K.one] 0, pOne_mul K [a] 0, pMul_comm K [b] [K.one] 0, pOne_mul K [b] 0] at h0
  exact h0

private lemma rf_two_ne_zero (K : FieldS) (h2 : K.add K.one K.one ≠ K.zero) :
    (ratFunc K).add (ratFunc K).one (ratFunc K).one ≠ (ratFunc K).zero := by
  intro h
  rw [← rfConst_one, ← rfConst_add, ← rfConst_zero] at h
  exact h2 (rfConst_inj K h)

/-- Any finite tuple of rational functions in `K(t)` can be cleared of denominators
    by multiplying by a single nonzero polynomial `D ∈ K[t]`. -/
private lemma rf_clear_denom (K : FieldS) {n : Nat} (v : Fin n → (ratFunc K).Carrier) :
    ∃ (D : List K.Carrier), ¬ pIsZero K D ∧
      ∃ (P : Fin n → List K.Carrier), ∀ i,
        (ratFunc K).mul (rfOfPoly K D) (v i) = rfOfPoly K (P i) := by
  induction n with
  | zero =>
    exact ⟨[K.one], pOne_ne_zero K, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨D1, hD1, P1, hP1⟩ := ih (fun i => v i.castSucc)
    obtain ⟨q, hlast⟩ := Quotient.exists_rep (v (Fin.last m))
    refine ⟨pMul K D1 q.den, pMul_ne_zero K hD1 q.den_nz,
      fun i => if h : i.val < m then pMul K q.den (P1 ⟨i.val, h⟩) else pMul K D1 q.num, ?_⟩
    intro i
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte]
      have hi : v i = v (⟨i.val, h⟩ : Fin m).castSucc := congrArg v (by ext; rfl)
      rw [hi, ← rfOfPoly_mul, (ratFunc K).mul_comm (rfOfPoly K D1) (rfOfPoly K q.den),
          (ratFunc K).mul_assoc, hP1 ⟨i.val, h⟩, rfOfPoly_mul]
    · simp only [h, ↓reduceDIte]
      let qf : (ratFunc K).Carrier := Quotient.mk (rfSetoid K) q
      have hi : v i = qf := by
        have heq : i = Fin.last m := by ext; have := i.isLt; simp [Fin.last]; omega
        rw [heq, ← hlast]
      have hmulq : (ratFunc K).mul (rfOfPoly K q.den) qf = rfOfPoly K q.num := by
        apply Quotient.sound
        show pEq K (pMul K (pMul K q.den q.num) [K.one]) (pMul K q.num (pMul K [K.one] q.den))
        exact pEq_trans K (pMul_comm K _ [K.one])
          (pEq_trans K (pOne_mul K _)
            (pEq_trans K (pMul_comm K q.den q.num)
              (pMul_congr K (pEq_refl K q.num) (pEq_symm K (pOne_mul K q.den)))))
      rw [hi, ← rfOfPoly_mul, (ratFunc K).mul_assoc, hmulq, rfOfPoly_mul]

/-! ## Section 5: Generic twisted quadratic valuation extension & biquaternion algebra -/

private noncomputable def extMul (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x y : Fin d → (ratFunc K).Carrier) : Fin d → (ratFunc K).Carrier :=
  fun k => kSum (ratFunc K) (fun i => kSum (ratFunc K) (fun j =>
    (ratFunc K).mul ((ratFunc K).mul (x i) (y j))
      (rfConst K (A.mul (stdBasis K i) (stdBasis K j) k))))

private lemma extMul_add_left (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x y z : Fin d → (ratFunc K).Carrier) :
    extMul K A (vecAdd (ratFunc K) x y) z = vecAdd (ratFunc K) (extMul K A x z) (extMul K A y z) := by
  funext k; simp only [extMul, vecAdd]
  rw [← kSum_add]; apply kSum_congr (ratFunc K); intro i
  rw [← kSum_add]; apply kSum_congr (ratFunc K); intro j
  rw [k_right_distrib, k_right_distrib]

private lemma extMul_add_right (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (x y z : Fin d → (ratFunc K).Carrier) :
    extMul K A x (vecAdd (ratFunc K) y z) = vecAdd (ratFunc K) (extMul K A x y) (extMul K A x z) := by
  funext k; simp only [extMul, vecAdd]
  rw [← kSum_add]; apply kSum_congr (ratFunc K); intro i
  rw [← kSum_add]; apply kSum_congr (ratFunc K); intro j
  rw [(ratFunc K).left_distrib, k_right_distrib]

private lemma extMul_smul_left (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (c : (ratFunc K).Carrier) (x y : Fin d → (ratFunc K).Carrier) :
    extMul K A (vecSmul (ratFunc K) c x) y = vecSmul (ratFunc K) c (extMul K A x y) := by
  funext k; simp only [extMul, vecSmul]
  rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro i
  rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro j
  rw [(ratFunc K).mul_assoc c (x i), (ratFunc K).mul_assoc c ((ratFunc K).mul (x i) (y j))]

private lemma extMul_smul_right (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (c : (ratFunc K).Carrier) (x y : Fin d → (ratFunc K).Carrier) :
    extMul K A x (vecSmul (ratFunc K) c y) = vecSmul (ratFunc K) c (extMul K A x y) := by
  funext k; simp only [extMul, vecSmul]
  rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro i
  rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro j
  rw [← (ratFunc K).mul_assoc (x i), (ratFunc K).mul_comm (x i) c,
      (ratFunc K).mul_assoc c (x i), (ratFunc K).mul_assoc c ((ratFunc K).mul (x i) (y j))]

private lemma extMul_linComb_left (K : FieldS) {d n : Nat} (A : FinDimAlg K d)
    (v : Fin n → Fin d → (ratFunc K).Carrier) (c : Fin n → (ratFunc K).Carrier)
    (y : Fin d → (ratFunc K).Carrier) :
    extMul K A (linComb (ratFunc K) v c) y = linComb (ratFunc K) (fun i => extMul K A (v i) y) c := by
  funext k; simp only [extMul, linComb]
  have h1 : ∀ a b,
      (ratFunc K).mul ((ratFunc K).mul (kSum (ratFunc K) (fun r => (ratFunc K).mul (c r) (v r a))) (y b))
        (rfConst K (A.mul (stdBasis K a) (stdBasis K b) k)) =
      kSum (ratFunc K) (fun r => (ratFunc K).mul (c r)
        ((ratFunc K).mul ((ratFunc K).mul (v r a) (y b))
          (rfConst K (A.mul (stdBasis K a) (stdBasis K b) k)))) := by
    intro a b
    rw [← kSum_mul_right, ← kSum_mul_right]
    apply kSum_congr (ratFunc K); intro r
    rw [(ratFunc K).mul_assoc (c r) (v r a), (ratFunc K).mul_assoc (c r) ((ratFunc K).mul (v r a) (y b))]
  rw [kSum_congr (ratFunc K) (fun a => kSum_congr (ratFunc K) (fun b => h1 a b))]
  rw [kSum_congr (ratFunc K) (fun a => kSum_comm (ratFunc K) (fun b r => _)), kSum_comm (ratFunc K)]
  apply kSum_congr (ratFunc K); intro r
  rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro a
  rw [← kSum_mul_left]

private lemma extMul_linComb_right (K : FieldS) {d n : Nat} (A : FinDimAlg K d)
    (x : Fin d → (ratFunc K).Carrier) (v : Fin n → Fin d → (ratFunc K).Carrier)
    (c : Fin n → (ratFunc K).Carrier) :
    extMul K A x (linComb (ratFunc K) v c) = linComb (ratFunc K) (fun i => extMul K A x (v i)) c := by
  funext k; simp only [extMul, linComb]
  have h1 : ∀ a b,
      (ratFunc K).mul ((ratFunc K).mul (x a) (kSum (ratFunc K) (fun r => (ratFunc K).mul (c r) (v r b))))
        (rfConst K (A.mul (stdBasis K a) (stdBasis K b) k)) =
      kSum (ratFunc K) (fun r => (ratFunc K).mul (c r)
        ((ratFunc K).mul ((ratFunc K).mul (x a) (v r b))
          (rfConst K (A.mul (stdBasis K a) (stdBasis K b) k)))) := by
    intro a b
    rw [← kSum_mul_left, ← kSum_mul_right]
    apply kSum_congr (ratFunc K); intro r
    rw [← (ratFunc K).mul_assoc (x a) (c r), (ratFunc K).mul_comm (x a) (c r),
        (ratFunc K).mul_assoc (c r) (x a), (ratFunc K).mul_assoc (c r) ((ratFunc K).mul (x a) (v r b))]
  rw [kSum_congr (ratFunc K) (fun a => kSum_congr (ratFunc K) (fun b => h1 a b))]
  rw [kSum_congr (ratFunc K) (fun a => kSum_comm (ratFunc K) (fun b r => _)), kSum_comm (ratFunc K)]
  apply kSum_congr (ratFunc K); intro r
  rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro a
  rw [← kSum_mul_left]

private lemma rfConst_kSum (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) :
    rfConst K (kSum K f) = kSum (ratFunc K) (fun i => rfConst K (f i)) := by
  induction n with
  | zero => exact rfConst_zero K
  | succ m ih => simp only [kSum, rfConst_add, ih]

private lemma extMul_rfConst (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (u v : Fin d → K.Carrier) :
    extMul K A (fun i => rfConst K (u i)) (fun i => rfConst K (v i)) =
      fun k => rfConst K (A.mul u v k) := by
  funext k; simp only [extMul]
  have hA : A.mul u v k = kSum K (fun i => kSum K (fun j =>
      K.mul (K.mul (u i) (v j)) (A.mul (stdBasis K i) (stdBasis K j) k))) := by
    have hv : A.mul u v = linComb K (fun i => linComb K (fun j => A.mul (stdBasis K i) (stdBasis K j)) v) u := by
      conv => lhs; rw [vec_expand K u, vec_expand K v]
      rw [alg_mul_linComb_left]
      congr 1; funext i
      exact alg_mul_linComb_right K A _ _ _
    have hk := congrFun hv k
    rw [hk]; simp only [linComb]
    apply kSum_congr K; intro i
    rw [← kSum_mul_left]
    apply kSum_congr K; intro j
    exact (K.mul_assoc _ _ _).symm
  rw [hA, rfConst_kSum]
  apply kSum_congr (ratFunc K); intro i
  rw [rfConst_kSum]
  apply kSum_congr (ratFunc K); intro j
  rw [rfConst_mul, rfConst_mul]

private noncomputable def extAlg (K : FieldS) (d : Nat) (A : FinDimAlg K d) :
    FinDimAlg (ratFunc K) d where
  one := fun k => rfConst K (A.one k)
  mul := extMul K A
  mul_assoc := fun x y z => by
    have hbasis : ∀ a b c : Fin d,
        extMul K A (extMul K A (stdBasis (ratFunc K) a) (stdBasis (ratFunc K) b)) (stdBasis (ratFunc K) c) =
        extMul K A (stdBasis (ratFunc K) a) (extMul K A (stdBasis (ratFunc K) b) (stdBasis (ratFunc K) c)) := by
      intro a b c
      have hstd : ∀ r : Fin d, stdBasis (ratFunc K) r = fun s => rfConst K (stdBasis K r s) := fun r => by
        funext s; simp only [stdBasis]; split
        · exact (rfConst_one K).symm
        · exact (rfConst_zero K).symm
      rw [hstd a, hstd b, hstd c, extMul_rfConst, extMul_rfConst, extMul_rfConst, extMul_rfConst, A.mul_assoc]
    conv => lhs; rw [vec_expand (ratFunc K) x]
    conv => rhs; rw [vec_expand (ratFunc K) x]
    rw [extMul_linComb_left, extMul_linComb_left, extMul_linComb_left]
    congr 1; funext a
    conv => lhs; rw [vec_expand (ratFunc K) y]
    conv => rhs; rw [vec_expand (ratFunc K) y]
    rw [extMul_linComb_right, extMul_linComb_left, extMul_linComb_left, extMul_linComb_right]
    congr 1; funext b
    conv => lhs; rw [vec_expand (ratFunc K) z]
    conv => rhs; rw [vec_expand (ratFunc K) z]
    rw [extMul_linComb_right, extMul_linComb_right, extMul_linComb_right]
    congr 1; funext c
    exact hbasis a b c
  one_mul := fun x => by
    conv => lhs; rw [vec_expand (ratFunc K) x]
    conv => rhs; rw [vec_expand (ratFunc K) x]
    rw [extMul_linComb_right]
    congr 1; funext i
    have hstd : stdBasis (ratFunc K) i = fun r => rfConst K (stdBasis K i r) := by
      funext r; simp only [stdBasis]; split
      · exact (rfConst_one K).symm
      · exact (rfConst_zero K).symm
    rw [hstd, extMul_rfConst, A.one_mul]
  mul_one := fun x => by
    conv => lhs; rw [vec_expand (ratFunc K) x]
    conv => rhs; rw [vec_expand (ratFunc K) x]
    rw [extMul_linComb_left]
    congr 1; funext i
    have hstd : stdBasis (ratFunc K) i = fun r => rfConst K (stdBasis K i r) := by
      funext r; simp only [stdBasis]; split
      · exact (rfConst_one K).symm
      · exact (rfConst_zero K).symm
    rw [hstd, extMul_rfConst, A.mul_one]
  mul_add_left := extMul_add_left K A
  mul_add_right := extMul_add_right K A
  mul_smul_left := extMul_smul_left K A
  mul_smul_right := extMul_smul_right K A
  one_ne_zero := fun h => by
    apply A.one_ne_zero
    funext k
    have hk := congrFun h k
    rw [show vecZero (ratFunc K) d k = rfConst K K.zero from (rfConst_zero K).symm] at hk
    exact rfConst_inj K hk

/-- An involutive `K`-algebra automorphism of `A`. -/
private structure AlgAuto2 (K : FieldS) (d : Nat) (A : FinDimAlg K d) where
  f : (Fin d → K.Carrier) → (Fin d → K.Carrier)
  f_add : ∀ x y, f (vecAdd K x y) = vecAdd K (f x) (f y)
  f_smul : ∀ c x, f (vecSmul K c x) = vecSmul K c (f x)
  f_mul : ∀ x y, f (A.mul x y) = A.mul (f x) (f y)
  f_one : f A.one = A.one
  f_invol : ∀ x, f (f x) = x

private lemma algAuto2_linComb (K : FieldS) {d n : Nat} {A : FinDimAlg K d} (θ : AlgAuto2 K d A)
    (v : Fin n → Fin d → K.Carrier) (c : Fin n → K.Carrier) :
    θ.f (linComb K v c) = linComb K (fun i => θ.f (v i)) c := by
  induction n with
  | zero =>
    have h0 : θ.f (vecZero K d) = vecZero K d := by
      have h1 : θ.f (vecSmul K K.zero (vecZero K d)) = vecSmul K K.zero (θ.f (vecZero K d)) :=
        θ.f_smul K.zero (vecZero K d)
      have hz : vecSmul K K.zero (vecZero K d) = vecZero K d := by funext k; exact k_zero_mul K _
      rw [hz] at h1; rw [h1]; funext k; exact k_zero_mul K _
    exact h0
  | succ m ih =>
    have hsplit : linComb K v c = vecAdd K (linComb K (fun i => v i.castSucc) (fun i => c i.castSucc))
        (vecSmul K (c (Fin.last m)) (v (Fin.last m))) := by
      funext k; simp only [linComb, kSum, vecAdd, vecSmul]
    have hsplit2 : linComb K (fun i => θ.f (v i)) c =
        vecAdd K (linComb K (fun i => θ.f (v i.castSucc)) (fun i => c i.castSucc))
                 (vecSmul K (c (Fin.last m)) (θ.f (v (Fin.last m)))) := by
      funext k; simp only [linComb, kSum, vecAdd, vecSmul]
    rw [hsplit, θ.f_add, θ.f_smul, ih, hsplit2]

private noncomputable def extAutoFn (K : FieldS) {d : Nat} {A : FinDimAlg K d} (θ : AlgAuto2 K d A)
    (x : Fin d → (ratFunc K).Carrier) : Fin d → (ratFunc K).Carrier :=
  fun k => kSum (ratFunc K) (fun i => (ratFunc K).mul (x i) (rfConst K (θ.f (stdBasis K i) k)))

private lemma extAutoFn_rfConst (K : FieldS) {d : Nat} {A : FinDimAlg K d} (θ : AlgAuto2 K d A)
    (u : Fin d → K.Carrier) :
    extAutoFn K θ (fun i => rfConst K (u i)) = fun k => rfConst K (θ.f u k) := by
  funext k; simp only [extAutoFn]
  have h1 : θ.f u k = kSum K (fun i => K.mul (u i) (θ.f (stdBasis K i) k)) := by
    have hv : θ.f u = linComb K (fun i => θ.f (stdBasis K i)) u := by
      conv => lhs; rw [vec_expand K u]
      exact algAuto2_linComb K θ _ _
    exact congrFun hv k
  rw [h1, rfConst_kSum]
  apply kSum_congr (ratFunc K); intro i
  rw [rfConst_mul]

private lemma extAutoFn_linComb (K : FieldS) {d n : Nat} {A : FinDimAlg K d} (θ : AlgAuto2 K d A)
    (v : Fin n → Fin d → (ratFunc K).Carrier) (c : Fin n → (ratFunc K).Carrier) :
    extAutoFn K θ (linComb (ratFunc K) v c) = linComb (ratFunc K) (fun i => extAutoFn K θ (v i)) c := by
  funext k; simp only [extAutoFn, linComb]
  have h1 : ∀ i,
      (ratFunc K).mul (kSum (ratFunc K) (fun r => (ratFunc K).mul (c r) (v r i)))
        (rfConst K (θ.f (stdBasis K i) k)) =
      kSum (ratFunc K) (fun r => (ratFunc K).mul (c r)
        ((ratFunc K).mul (v r i) (rfConst K (θ.f (stdBasis K i) k)))) := by
    intro i
    rw [← kSum_mul_right]
    apply kSum_congr (ratFunc K); intro r
    exact (ratFunc K).mul_assoc _ _ _
  rw [kSum_congr (ratFunc K) h1, kSum_comm (ratFunc K)]
  apply kSum_congr (ratFunc K); intro r
  rw [← kSum_mul_left]

private noncomputable def extAuto (K : FieldS) (d : Nat) (A : FinDimAlg K d) (θ : AlgAuto2 K d A) :
    AlgAuto2 (ratFunc K) d (extAlg K d A) where
  f := extAutoFn K θ
  f_add := fun x y => by
    funext k; simp only [extAutoFn, vecAdd]
    rw [← kSum_add]; apply kSum_congr (ratFunc K); intro i
    exact k_right_distrib (ratFunc K) _ _ _
  f_smul := fun c x => by
    funext k; simp only [extAutoFn, vecSmul]
    rw [← kSum_mul_left]; apply kSum_congr (ratFunc K); intro i
    exact (ratFunc K).mul_assoc _ _ _
  f_mul := fun x y => by
    show extAutoFn K θ (extMul K A x y) = extMul K A (extAutoFn K θ x) (extAutoFn K θ y)
    conv => lhs; rw [vec_expand (ratFunc K) x]
    conv => rhs; rw [vec_expand (ratFunc K) x]
    rw [extMul_linComb_left, extAutoFn_linComb, extAutoFn_linComb, extMul_linComb_left]
    congr 1; funext a
    conv => lhs; rw [vec_expand (ratFunc K) y]
    conv => rhs; rw [vec_expand (ratFunc K) y]
    rw [extMul_linComb_right, extAutoFn_linComb, extAutoFn_linComb, extMul_linComb_right]
    congr 1; funext b
    have hstd : ∀ r : Fin d, stdBasis (ratFunc K) r = fun s => rfConst K (stdBasis K r s) := fun r => by
      funext s; simp only [stdBasis]; split
      · exact (rfConst_one K).symm
      · exact (rfConst_zero K).symm
    rw [hstd a, hstd b, extMul_rfConst, extAutoFn_rfConst, extAutoFn_rfConst,
        extAutoFn_rfConst, extMul_rfConst, θ.f_mul]
  f_one := by
    show extAutoFn K θ (fun k => rfConst K (A.one k)) = fun k => rfConst K (A.one k)
    rw [extAutoFn_rfConst, θ.f_one]
  f_invol := fun x => by
    conv => lhs; rw [vec_expand (ratFunc K) x]
    conv => rhs; rw [vec_expand (ratFunc K) x]
    rw [extAutoFn_linComb, extAutoFn_linComb]
    congr 1; funext a
    have hstd : stdBasis (ratFunc K) a = fun s => rfConst K (stdBasis K a s) := by
      funext s; simp only [stdBasis]; split
      · exact (rfConst_one K).symm
      · exact (rfConst_zero K).symm
    rw [hstd, extAutoFn_rfConst, extAutoFn_rfConst, θ.f_invol]

private def fstHalf {d : Nat} {α : Type} (x : Fin (d + d) → α) : Fin d → α :=
  fun i => x ⟨i.val, by have := i.isLt; omega⟩

private def sndHalf {d : Nat} {α : Type} (x : Fin (d + d) → α) : Fin d → α :=
  fun i => x ⟨d + i.val, by have := i.isLt; omega⟩

private def joinHalf {d : Nat} {α : Type} (u v : Fin d → α) : Fin (d + d) → α :=
  fun i => if h : i.val < d then u ⟨i.val, h⟩ else v ⟨i.val - d, by have := i.isLt; omega⟩

private lemma fstHalf_joinHalf {d : Nat} {α : Type} (u v : Fin d → α) :
    fstHalf (joinHalf u v) = u := by
  funext i; simp only [fstHalf, joinHalf, i.isLt, ↓reduceDIte]

private lemma sndHalf_joinHalf {d : Nat} {α : Type} (u v : Fin d → α) :
    sndHalf (joinHalf u v) = v := by
  funext i; simp only [sndHalf, joinHalf]
  have h : ¬ (d + i.val < d) := by omega
  simp only [h, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private lemma joinHalf_eta {d : Nat} {α : Type} (x : Fin (d + d) → α) :
    joinHalf (fstHalf x) (sndHalf x) = x := by
  funext i; simp only [joinHalf, fstHalf, sndHalf]
  split
  · rfl
  · rename_i h; congr 1; ext; dsimp only; omega

private lemma joinHalf_vecAdd (K : FieldS) {d : Nat} (u1 v1 u2 v2 : Fin d → K.Carrier) :
    vecAdd K (joinHalf u1 v1) (joinHalf u2 v2) = joinHalf (vecAdd K u1 u2) (vecAdd K v1 v2) := by
  funext i; simp only [vecAdd, joinHalf]; split <;> rfl

private lemma joinHalf_vecSmul (K : FieldS) {d : Nat} (c : K.Carrier) (u v : Fin d → K.Carrier) :
    vecSmul K c (joinHalf u v) = joinHalf (vecSmul K c u) (vecSmul K c v) := by
  funext i; simp only [vecSmul, joinHalf]; split <;> rfl

private lemma vecAdd_zero_right (K : FieldS) {d : Nat} (x : Fin d → K.Carrier) :
    vecAdd K x (vecZero K d) = x := by
  funext k; exact k_add_zero K (x k)

private lemma vecAdd_zero_left (K : FieldS) {d : Nat} (x : Fin d → K.Carrier) :
    vecAdd K (vecZero K d) x = x := by
  funext k; exact K.zero_add (x k)

private noncomputable def twistedMul (K : FieldS) (d : Nat) (A : FinDimAlg K d)
    (θ : AlgAuto2 K d A) (x y : Fin (d + d) → (ratFunc K).Carrier) :
    Fin (d + d) → (ratFunc K).Carrier :=
  let E := extAlg K d A
  let Θ := extAuto K d A θ
  joinHalf
    (vecAdd (ratFunc K) (E.mul (fstHalf x) (fstHalf y))
      (vecSmul (ratFunc K) (rfT K) (E.mul (sndHalf x) (Θ.f (sndHalf y)))))
    (vecAdd (ratFunc K) (E.mul (fstHalf x) (sndHalf y))
      (E.mul (sndHalf x) (Θ.f (fstHalf y))))

/-- Twisted quadratic algebra `(A ⊗_K K(t))[β; θ] / (β² - t)` of dimension `2d` over `K(t)`. -/
private noncomputable def twistedAlg (K : FieldS) (d : Nat) (A : FinDimAlg K d)
    (θ : AlgAuto2 K d A) : FinDimAlg (ratFunc K) (d + d) where
  one := joinHalf (extAlg K d A).one (vecZero (ratFunc K) d)
  mul := twistedMul K d A θ
  mul_assoc := fun x y z => by
    simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf]
    congr 1
    · rw [(extAlg K d A).mul_add_left, (extAlg K d A).mul_smul_left, (extAlg K d A).mul_add_left,
          vecSmul_add, (extAlg K d A).mul_add_right, (extAlg K d A).mul_smul_right,
          (extAuto K d A θ).f_add, (extAuto K d A θ).f_mul, (extAuto K d A θ).f_mul,
          (extAuto K d A θ).f_invol, (extAlg K d A).mul_add_right, vecSmul_add,
          (extAlg K d A).mul_assoc, (extAlg K d A).mul_assoc,
          (extAlg K d A).mul_assoc, (extAlg K d A).mul_assoc,
          vecAdd_assoc, vecAdd_assoc]
      congr 1
      rw [← vecAdd_assoc (ratFunc K) (vecSmul (ratFunc K) (rfT K) ((extAlg K d A).mul (sndHalf x) ((extAlg K d A).mul ((extAuto K d A θ).f (sndHalf y)) (fstHalf z)))),
          vecAdd_comm (ratFunc K) (vecSmul (ratFunc K) (rfT K) ((extAlg K d A).mul (sndHalf x) ((extAlg K d A).mul ((extAuto K d A θ).f (sndHalf y)) (fstHalf z)))),
          vecAdd_assoc]
      congr 1
      rw [vecAdd_comm]
    · rw [(extAlg K d A).mul_add_left, (extAlg K d A).mul_smul_left, (extAlg K d A).mul_add_left,
          (extAlg K d A).mul_add_right, (extAuto K d A θ).f_add, (extAuto K d A θ).f_mul,
          (extAuto K d A θ).f_smul, (extAuto K d A θ).f_mul, (extAuto K d A θ).f_invol,
          (extAlg K d A).mul_add_right, (extAlg K d A).mul_smul_right,
          (extAlg K d A).mul_assoc, (extAlg K d A).mul_assoc,
          (extAlg K d A).mul_assoc, (extAlg K d A).mul_assoc,
          vecAdd_assoc, vecAdd_assoc]
      congr 1
      rw [← vecAdd_assoc (ratFunc K) (vecSmul (ratFunc K) (rfT K) ((extAlg K d A).mul (sndHalf x) ((extAlg K d A).mul ((extAuto K d A θ).f (sndHalf y)) (sndHalf z)))),
          vecAdd_comm (ratFunc K) (vecSmul (ratFunc K) (rfT K) ((extAlg K d A).mul (sndHalf x) ((extAlg K d A).mul ((extAuto K d A θ).f (sndHalf y)) (sndHalf z)))),
          vecAdd_assoc]
      congr 1
      rw [vecAdd_comm]
  one_mul := fun x => by
    simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf,
               (extAlg K d A).one_mul, alg_mul_zero_left, vecSmul_zero,
               vecAdd_zero_right, joinHalf_eta]
  mul_one := fun x => by
    have hΘ0 : (extAuto K d A θ).f (vecZero (ratFunc K) d) = vecZero (ratFunc K) d := by
      have h1 := (extAuto K d A θ).f_smul (ratFunc K).zero (vecZero (ratFunc K) d)
      have hz : vecSmul (ratFunc K) (ratFunc K).zero (vecZero (ratFunc K) d) = vecZero (ratFunc K) d := by
        funext k; exact k_zero_mul (ratFunc K) _
      rw [hz] at h1; rw [h1]; funext k; exact k_zero_mul (ratFunc K) _
    simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf, hΘ0,
               (extAuto K d A θ).f_one, (extAlg K d A).mul_one, alg_mul_zero_right,
               vecSmul_zero, vecAdd_zero_right, vecAdd_zero_left, joinHalf_eta]
  mul_add_left := fun x y z => by
    have hfst : fstHalf (vecAdd (ratFunc K) x y) = vecAdd (ratFunc K) (fstHalf x) (fstHalf y) := rfl
    have hsnd : sndHalf (vecAdd (ratFunc K) x y) = vecAdd (ratFunc K) (sndHalf x) (sndHalf y) := rfl
    simp only [twistedMul, hfst, hsnd, (extAlg K d A).mul_add_left, vecSmul_add, joinHalf_vecAdd]
    congr 1
    · rw [vecAdd_assoc, ← vecAdd_assoc (ratFunc K) ((extAlg K d A).mul (fstHalf y) (fstHalf z)),
          vecAdd_comm (ratFunc K) ((extAlg K d A).mul (fstHalf y) (fstHalf z)), vecAdd_assoc, ← vecAdd_assoc]
    · rw [vecAdd_assoc, ← vecAdd_assoc (ratFunc K) ((extAlg K d A).mul (fstHalf y) (sndHalf z)),
          vecAdd_comm (ratFunc K) ((extAlg K d A).mul (fstHalf y) (sndHalf z)), vecAdd_assoc, ← vecAdd_assoc]
  mul_add_right := fun x y z => by
    have hfst : fstHalf (vecAdd (ratFunc K) y z) = vecAdd (ratFunc K) (fstHalf y) (fstHalf z) := rfl
    have hsnd : sndHalf (vecAdd (ratFunc K) y z) = vecAdd (ratFunc K) (sndHalf y) (sndHalf z) := rfl
    simp only [twistedMul, hfst, hsnd, (extAuto K d A θ).f_add, (extAlg K d A).mul_add_right,
               vecSmul_add, joinHalf_vecAdd]
    congr 1
    · rw [vecAdd_assoc, ← vecAdd_assoc (ratFunc K) ((extAlg K d A).mul (fstHalf x) (fstHalf z)),
          vecAdd_comm (ratFunc K) ((extAlg K d A).mul (fstHalf x) (fstHalf z)), vecAdd_assoc, ← vecAdd_assoc]
    · rw [vecAdd_assoc, ← vecAdd_assoc (ratFunc K) ((extAlg K d A).mul (fstHalf x) (sndHalf z)),
          vecAdd_comm (ratFunc K) ((extAlg K d A).mul (fstHalf x) (sndHalf z)), vecAdd_assoc, ← vecAdd_assoc]
  mul_smul_left := fun c x y => by
    have hfst : fstHalf (vecSmul (ratFunc K) c x) = vecSmul (ratFunc K) c (fstHalf x) := rfl
    have hsnd : sndHalf (vecSmul (ratFunc K) c x) = vecSmul (ratFunc K) c (sndHalf x) := rfl
    simp only [twistedMul, hfst, hsnd, (extAlg K d A).mul_smul_left, joinHalf_vecSmul, vecSmul_add]
    congr 1; congr 1
    rw [vecSmul_smul, vecSmul_smul, (ratFunc K).mul_comm (rfT K) c]
  mul_smul_right := fun c x y => by
    have hfst : fstHalf (vecSmul (ratFunc K) c y) = vecSmul (ratFunc K) c (fstHalf y) := rfl
    have hsnd : sndHalf (vecSmul (ratFunc K) c y) = vecSmul (ratFunc K) c (sndHalf y) := rfl
    simp only [twistedMul, hfst, hsnd, (extAuto K d A θ).f_smul, (extAlg K d A).mul_smul_right,
               joinHalf_vecSmul, vecSmul_add]
    congr 1; congr 1
    rw [vecSmul_smul, vecSmul_smul, (ratFunc K).mul_comm (rfT K) c]
  one_ne_zero := fun h => by
    apply (extAlg K d A).one_ne_zero
    have h1 := congrArg fstHalf h
    rw [fstHalf_joinHalf] at h1
    exact h1

/-- Polynomial vector embedding `K[t]^d ↪ K(t)^d`. -/
private def polyVec (K : FieldS) {d : Nat} (P : Fin d → List K.Carrier) :
    Fin d → (ratFunc K).Carrier :=
  fun i => rfOfPoly K (P i)

/-- Coefficient of `t^n` of a polynomial vector `P ∈ K[t]^d`, as a vector in `K^d`. -/
private def vecCoeff (K : FieldS) {d : Nat} (P : Fin d → List K.Carrier) (n : Nat) :
    Fin d → K.Carrier :=
  fun i => pCoeff K (P i) n

private def pSumList (K : FieldS) {n : Nat} (f : Fin n → List K.Carrier) : List K.Carrier :=
  match n with
  | 0 => []
  | m + 1 => pAdd K (pSumList K (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

private lemma pCoeff_pSumList (K : FieldS) {n : Nat} (f : Fin n → List K.Carrier) (r : Nat) :
    pCoeff K (pSumList K f) r = kSum K (fun i => pCoeff K (f i) r) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [pSumList, pCoeff_pAdd, kSum, ih]

private lemma rfOfPoly_pSumList (K : FieldS) {n : Nat} (f : Fin n → List K.Carrier) :
    rfOfPoly K (pSumList K f) = kSum (ratFunc K) (fun i => rfOfPoly K (f i)) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [pSumList, kSum, ← rfOfPoly_add, ih]

private lemma extMul_polyVec (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (P Q : Fin d → List K.Carrier) :
    ∃ R : Fin d → List K.Carrier,
      extMul K A (polyVec K P) (polyVec K Q) = polyVec K R ∧
      ∀ n, vecCoeff K R n = fun k => kSum K (fun r : Fin (n + 1) =>
        A.mul (vecCoeff K P r.val) (vecCoeff K Q (n - r.val)) k) := by
  let R : Fin d → List K.Carrier := fun k =>
    pSumList K (fun i : Fin d => pSumList K (fun j : Fin d =>
      pScale K (A.mul (stdBasis K i) (stdBasis K j) k) (pMul K (P i) (Q j))))
  refine ⟨R, ?_, ?_⟩
  · funext k
    simp only [extMul, polyVec, R, rfOfPoly_pSumList]
    apply kSum_congr (ratFunc K); intro i
    apply kSum_congr (ratFunc K); intro j
    rw [rfOfPoly_mul, rfConst, rfOfPoly_mul]
    apply Quotient.sound
    show pEq K (pMul K (pMul K (pMul K (P i) (Q j)) [A.mul (stdBasis K i) (stdBasis K j) k]) [K.one])
               (pMul K (pScale K (A.mul (stdBasis K i) (stdBasis K j) k) (pMul K (P i) (Q j))) [K.one])
    apply pMul_congr K _ (pEq_refl K _)
    intro n
    rw [pMul_comm K _ [_] n, pMul, pCoeff_pAdd, pCoeff_pScale]
    cases n with
    | zero => simp only [pCoeff, k_add_zero]
    | succ m => simp only [pMul, pCoeff, k_add_zero]
  · intro n; funext k
    simp only [vecCoeff, R, pCoeff_pSumList, pCoeff_pScale, pCoeff_pMul, pConv]
    have h1 : ∀ i j : Fin d,
        K.mul (A.mul (stdBasis K i) (stdBasis K j) k)
          (kSum K (fun r : Fin (n + 1) => K.mul (pCoeff K (P i) r.val) (pCoeff K (Q j) (n - r.val)))) =
        kSum K (fun r : Fin (n + 1) =>
          K.mul (K.mul (pCoeff K (P i) r.val) (pCoeff K (Q j) (n - r.val)))
            (A.mul (stdBasis K i) (stdBasis K j) k)) := by
      intro i j
      rw [← kSum_mul_left]
      apply kSum_congr K; intro r
      exact K.mul_comm _ _
    rw [kSum_congr K (fun i => kSum_congr K (fun j => h1 i j))]
    rw [kSum_congr K (fun i => kSum_comm K (fun j r => _)), kSum_comm K]
    apply kSum_congr K; intro r
    have hA : A.mul (vecCoeff K P r.val) (vecCoeff K Q (n - r.val)) =
        linComb K (fun i => linComb K (fun j => A.mul (stdBasis K i) (stdBasis K j))
          (vecCoeff K Q (n - r.val))) (vecCoeff K P r.val) := by
      conv => lhs; rw [vec_expand K (vecCoeff K P r.val), vec_expand K (vecCoeff K Q (n - r.val))]
      rw [alg_mul_linComb_left]
      congr 1; funext i
      exact alg_mul_linComb_right K A _ _ _
    rw [congrFun hA k]
    simp only [linComb, vecCoeff]
    apply kSum_congr K; intro i
    rw [← kSum_mul_left]
    apply kSum_congr K; intro j
    exact K.mul_assoc _ _ _

private lemma extAutoFn_polyVec (K : FieldS) {d : Nat} {A : FinDimAlg K d} (θ : AlgAuto2 K d A)
    (P : Fin d → List K.Carrier) :
    ∃ R : Fin d → List K.Carrier,
      extAutoFn K θ (polyVec K P) = polyVec K R ∧
      ∀ n, vecCoeff K R n = θ.f (vecCoeff K P n) := by
  let R : Fin d → List K.Carrier := fun k =>
    pSumList K (fun i : Fin d => pScale K (θ.f (stdBasis K i) k) (P i))
  refine ⟨R, ?_, ?_⟩
  · funext k
    simp only [extAutoFn, polyVec, R, rfOfPoly_pSumList]
    apply kSum_congr (ratFunc K); intro i
    rw [rfConst, rfOfPoly_mul]
    apply Quotient.sound
    show pEq K (pMul K (pMul K (P i) [θ.f (stdBasis K i) k]) [K.one])
               (pMul K (pScale K (θ.f (stdBasis K i) k) (P i)) [K.one])
    apply pMul_congr K _ (pEq_refl K _)
    intro n
    rw [pMul_comm K _ [_] n, pMul, pCoeff_pAdd, pCoeff_pScale]
    cases n with
    | zero => simp only [pCoeff, k_add_zero]
    | succ m => simp only [pMul, pCoeff, k_add_zero]
  · intro n; funext k
    simp only [vecCoeff, R, pCoeff_pSumList, pCoeff_pScale]
    have hv : θ.f (vecCoeff K P n) = linComb K (fun i => θ.f (stdBasis K i)) (vecCoeff K P n) := by
      conv => lhs; rw [vec_expand K (vecCoeff K P n)]
      exact algAuto2_linComb K θ _ _
    rw [congrFun hv k]
    simp only [linComb, vecCoeff]
    apply kSum_congr K; intro i
    exact K.mul_comm _ _

/-- Key 1-step valuation theorem: if `A` has no nonzero zero-divisors over `K`, then
    the twisted quadratic algebra `twistedAlg K d A θ` has no nonzero zero-divisors over `K(t)`. -/
private lemma twistedAlg_noZeroDiv (K : FieldS) (d : Nat) (A : FinDimAlg K d)
    (θ : AlgAuto2 K d A)
    (hNZD : ∀ x y : Fin d → K.Carrier, A.mul x y = vecZero K d → x = vecZero K d ∨ y = vecZero K d) :
    ∀ x y : Fin (d + d) → (ratFunc K).Carrier,
      (twistedAlg K d A θ).mul x y = vecZero (ratFunc K) (d + d) →
      x = vecZero (ratFunc K) (d + d) ∨ y = vecZero (ratFunc K) (d + d) := by
  intro x y hxy
  by_cases hx : x = vecZero (ratFunc K) (d + d)
  · exact Or.inl hx
  by_cases hy : y = vecZero (ratFunc K) (d + d)
  · exact Or.inr hy
  exfalso
  obtain ⟨Dx, hDx, Px, hPx⟩ := rf_clear_denom K x
  obtain ⟨Dy, hDy, Py, hPy⟩ := rf_clear_denom K y
  have hDx_nz : rfOfPoly K Dx ≠ (ratFunc K).zero := fun h => hDx ((rfOfPoly_eq_zero_iff K Dx).mp h)
  have hDy_nz : rfOfPoly K Dy ≠ (ratFunc K).zero := fun h => hDy ((rfOfPoly_eq_zero_iff K Dy).mp h)
  have hPx_eq : vecSmul (ratFunc K) (rfOfPoly K Dx) x = polyVec K Px := funext hPx
  have hPy_eq : vecSmul (ratFunc K) (rfOfPoly K Dy) y = polyVec K Py := funext hPy
  have hPxy : twistedMul K d A θ (polyVec K Px) (polyVec K Py) = vecZero (ratFunc K) (d + d) := by
    rw [← hPx_eq, ← hPy_eq]
    show (twistedAlg K d A θ).mul (vecSmul (ratFunc K) (rfOfPoly K Dx) x)
           (vecSmul (ratFunc K) (rfOfPoly K Dy) y) = _
    rw [(twistedAlg K d A θ).mul_smul_left, (twistedAlg K d A θ).mul_smul_right, hxy,
        vecSmul_zero, vecSmul_zero]
  let p1 := fstHalf Px; let q1 := sndHalf Px
  let p2 := fstHalf Py; let q2 := sndHalf Py
  have h1_nz : ∃ m : Nat, (if m % 2 = 0 then vecCoeff K p1 (m / 2) else vecCoeff K q1 (m / 2)) ≠ vecZero K d := by
    apply Classical.byContradiction; intro hall
    apply hx; funext i
    have hPi : pIsZero K (Px i) := by
      intro n
      by_cases hi : i.val < d
      · have h0 : vecCoeff K p1 n = vecZero K d :=
          Classical.byContradiction (fun hne => hall ⟨2 * n, by
            have heven : (2 * n) % 2 = 0 := by omega
            have hdiv : (2 * n) / 2 = n := by omega
            simp only [heven, hdiv, ↓reduceIte]; exact hne⟩)
        have hcoord := congrFun h0 ⟨i.val, hi⟩
        exact hcoord
      · have h0 : vecCoeff K q1 n = vecZero K d :=
          Classical.byContradiction (fun hne => hall ⟨2 * n + 1, by
            have hodd : ¬ ((2 * n + 1) % 2 = 0) := by omega
            have hdiv : (2 * n + 1) / 2 = n := by omega
            simp only [hodd, hdiv, ↓reduceIte]; exact hne⟩)
        have hcoord := congrFun h0 ⟨i.val - d, by have := i.isLt; omega⟩
        have hidx : (⟨d + (i.val - d), by have := i.isLt; omega⟩ : Fin (d + d)) = i := by
          ext; dsimp only; omega
        change pCoeff K (Px ⟨d + (i.val - d), _⟩) n = K.zero at hcoord
        rw [hidx] at hcoord
        exact hcoord
    have hmul0 : (ratFunc K).mul (rfOfPoly K Dx) (x i) = (ratFunc K).zero := by
      rw [hPx i]; exact (rfOfPoly_eq_zero_iff K (Px i)).mpr hPi
    exact Classical.byContradiction (fun hxi => k_mul_ne_zero (ratFunc K) hDx_nz hxi hmul0)
  have h2_nz : ∃ m : Nat, (if m % 2 = 0 then vecCoeff K p2 (m / 2) else vecCoeff K q2 (m / 2)) ≠ vecZero K d := by
    apply Classical.byContradiction; intro hall
    apply hy; funext i
    have hPi : pIsZero K (Py i) := by
      intro n
      by_cases hi : i.val < d
      · have h0 : vecCoeff K p2 n = vecZero K d :=
          Classical.byContradiction (fun hne => hall ⟨2 * n, by
            have heven : (2 * n) % 2 = 0 := by omega
            have hdiv : (2 * n) / 2 = n := by omega
            simp only [heven, hdiv, ↓reduceIte]; exact hne⟩)
        exact congrFun h0 ⟨i.val, hi⟩
      · have h0 : vecCoeff K q2 n = vecZero K d :=
          Classical.byContradiction (fun hne => hall ⟨2 * n + 1, by
            have hodd : ¬ ((2 * n + 1) % 2 = 0) := by omega
            have hdiv : (2 * n + 1) / 2 = n := by omega
            simp only [hodd, hdiv, ↓reduceIte]; exact hne⟩)
        have hcoord := congrFun h0 ⟨i.val - d, by have := i.isLt; omega⟩
        have hidx : (⟨d + (i.val - d), by have := i.isLt; omega⟩ : Fin (d + d)) = i := by
          ext; dsimp only; omega
        change pCoeff K (Py ⟨d + (i.val - d), _⟩) n = K.zero at hcoord
        rw [hidx] at hcoord
        exact hcoord
    have hmul0 : (ratFunc K).mul (rfOfPoly K Dy) (y i) = (ratFunc K).zero := by
      rw [hPy i]; exact (rfOfPoly_eq_zero_iff K (Py i)).mpr hPi
    exact Classical.byContradiction (fun hyi => k_mul_ne_zero (ratFunc K) hDy_nz hyi hmul0)
  obtain ⟨m1, hm1, hm1_min⟩ := exists_min_nat _ h1_nz
  obtain ⟨m2, hm2, hm2_min⟩ := exists_min_nat _ h2_nz
  -- Extract polynomial representations of the 4 products in twistedMul
  obtain ⟨Tp2, hTp2_eq, hTp2_c⟩ := extAutoFn_polyVec K θ p2
  obtain ⟨Tq2, hTq2_eq, hTq2_c⟩ := extAutoFn_polyVec K θ q2
  obtain ⟨Rpp, hRpp_eq, hRpp_c⟩ := extMul_polyVec K A p1 p2
  obtain ⟨Rqq, hRqq_eq, hRqq_c⟩ := extMul_polyVec K A q1 Tq2
  obtain ⟨Rpq, hRpq_eq, hRpq_c⟩ := extMul_polyVec K A p1 q2
  obtain ⟨Rqp, hRqp_eq, hRqp_c⟩ := extMul_polyVec K A q1 Tp2
  -- Extract vanishing of fstHalf and sndHalf of hPxy as polynomial identities
  have hfst_zero : ∀ n, vecAdd K (vecCoeff K Rpp n)
      (match n with | 0 => vecZero K d | r + 1 => vecCoeff K Rqq r) = vecZero K d := by
    have h1 := congrArg fstHalf hPxy
    simp only [twistedMul, fstHalf_joinHalf] at h1
    have hfp1 : fstHalf (polyVec K Px) = polyVec K p1 := rfl
    have hsp1 : sndHalf (polyVec K Px) = polyVec K q1 := rfl
    have hfp2 : fstHalf (polyVec K Py) = polyVec K p2 := rfl
    have hsp2 : sndHalf (polyVec K Py) = polyVec K q2 := rfl
    change vecAdd (ratFunc K) (extMul K A (fstHalf (polyVec K Px)) (fstHalf (polyVec K Py)))
      (vecSmul (ratFunc K) (rfT K) (extMul K A (sndHalf (polyVec K Px))
        (extAutoFn K θ (sndHalf (polyVec K Py))))) = vecZero (ratFunc K) d at h1
    rw [hfp1, hsp1, hfp2, hsp2, hTq2_eq, hRpp_eq, hRqq_eq] at h1
    intro n; funext k
    have hk := congrFun h1 k
    simp only [vecAdd, vecSmul, polyVec, rfT, rfOfPoly_mul, rfOfPoly_add, vecZero] at hk
    have hiz := (rfOfPoly_eq_zero_iff K _).mp hk n
    rw [pCoeff_pAdd] at hiz
    have hshift : pCoeff K (pMul K [K.zero, K.one] (Rqq k)) n =
        match n with | 0 => K.zero | r + 1 => pCoeff K (Rqq k) r := by
      show pCoeff K (pAdd K (pScale K K.zero (Rqq k)) (K.zero :: pMul K [K.one] (Rqq k))) n = _
      rw [pCoeff_pAdd, pCoeff_pScale, k_zero_mul, K.zero_add]
      cases n with
      | zero => rfl
      | succ r =>
        simp only [pCoeff]
        rw [pOne_mul K (Rqq k) r]
    rw [hshift] at hiz
    cases n with
    | zero => exact hiz
    | succ r => exact hiz
  have hsnd_zero : ∀ n, vecAdd K (vecCoeff K Rpq n) (vecCoeff K Rqp n) = vecZero K d := by
    have h1 := congrArg sndHalf hPxy
    simp only [twistedMul, sndHalf_joinHalf] at h1
    have hfp1 : fstHalf (polyVec K Px) = polyVec K p1 := rfl
    have hsp1 : sndHalf (polyVec K Px) = polyVec K q1 := rfl
    have hfp2 : fstHalf (polyVec K Py) = polyVec K p2 := rfl
    have hsp2 : sndHalf (polyVec K Py) = polyVec K q2 := rfl
    change vecAdd (ratFunc K) (extMul K A (fstHalf (polyVec K Px)) (sndHalf (polyVec K Py)))
      (extMul K A (sndHalf (polyVec K Px)) (extAutoFn K θ (fstHalf (polyVec K Py)))) =
      vecZero (ratFunc K) d at h1
    rw [hfp1, hsp1, hfp2, hsp2, hTp2_eq, hRpq_eq, hRqp_eq] at h1
    intro n; funext k
    have hk := congrFun h1 k
    simp only [vecAdd, polyVec, rfOfPoly_add, vecZero] at hk
    have hiz := (rfOfPoly_eq_zero_iff K _).mp hk n
    rw [pCoeff_pAdd] at hiz
    exact hiz
  -- Helper: θ.f preserves nonzeroness
  have hθ_nz : ∀ v, v ≠ vecZero K d → θ.f v ≠ vecZero K d := fun v hv h0 => by
    apply hv
    have h1 := congrArg θ.f h0
    rw [θ.f_invol] at h1
    have hz : θ.f (vecZero K d) = vecZero K d := by
      have h2 := θ.f_smul K.zero (vecZero K d)
      have hz0 : vecSmul K K.zero (vecZero K d) = vecZero K d := by funext k; exact k_zero_mul K _
      rw [hz0] at h2; rw [h2]; funext k; exact k_zero_mul K _
    exact h1.trans hz
  have hmul_nz : ∀ u v, u ≠ vecZero K d → v ≠ vecZero K d → A.mul u v ≠ vecZero K d :=
    fun u v hu hv h0 => (hNZD u v h0).elim hu hv
  -- Helper: vanishing of p1/q1/p2/q2 below their minimum valuations
  have hp1_lt : ∀ r, 2 * r < m1 → vecCoeff K p1 r = vecZero K d := fun r hr =>
    Classical.byContradiction (fun hne => hm1_min (2 * r) hr (by
      have hmod : (2 * r) % 2 = 0 := by omega
      have hdiv : (2 * r) / 2 = r := by omega
      simp only [hmod, hdiv, ↓reduceIte]; exact hne))
  have hq1_lt : ∀ s, 2 * s + 1 < m1 → vecCoeff K q1 s = vecZero K d := fun s hs =>
    Classical.byContradiction (fun hne => hm1_min (2 * s + 1) hs (by
      have hmod : ¬ ((2 * s + 1) % 2 = 0) := by omega
      have hdiv : (2 * s + 1) / 2 = s := by omega
      simp only [hmod, hdiv, ↓reduceIte]; exact hne))
  have hp2_lt : ∀ r, 2 * r < m2 → vecCoeff K p2 r = vecZero K d := fun r hr =>
    Classical.byContradiction (fun hne => hm2_min (2 * r) hr (by
      have hmod : (2 * r) % 2 = 0 := by omega
      have hdiv : (2 * r) / 2 = r := by omega
      simp only [hmod, hdiv, ↓reduceIte]; exact hne))
  have hq2_lt : ∀ s, 2 * s + 1 < m2 → vecCoeff K q2 s = vecZero K d := fun s hs =>
    Classical.byContradiction (fun hne => hm2_min (2 * s + 1) hs (by
      have hmod : ¬ ((2 * s + 1) % 2 = 0) := by omega
      have hdiv : (2 * s + 1) / 2 = s := by omega
      simp only [hmod, hdiv, ↓reduceIte]; exact hne))
  -- Helper: if all terms in a convolution vanish, the convolution is 0
  have hconv_zero : ∀ (f g : Nat → Fin d → K.Carrier) (n : Nat),
      (∀ r ≤ n, f r = vecZero K d ∨ g (n - r) = vecZero K d) →
      (fun k => kSum K (fun r : Fin (n + 1) => A.mul (f r.val) (g (n - r.val)) k)) = vecZero K d := by
    intro f g n hall; funext k
    change kSum K _ = K.zero
    rw [← kSum_zero K]; apply kSum_congr K; intro r
    rcases hall r.val (by omega) with hf | hg
    · rw [hf, alg_mul_zero_left]; rfl
    · rw [hg, alg_mul_zero_right]; rfl
  have hconv_single : ∀ (f g : Nat → Fin d → K.Carrier) (a b : Nat),
      (∀ r < a, f r = vecZero K d) → (∀ s < b, g s = vecZero K d) →
      (fun k => kSum K (fun r : Fin (a + b + 1) => A.mul (f r.val) (g (a + b - r.val)) k)) =
      A.mul (f a) (g b) := by
    intro f g a b hfa hgb; funext k
    rw [kSum_single K _ ⟨a, by omega⟩]
    · have hsub : a + b - a = b := by omega
      rw [hsub]
    · intro r hr
      have hne : r.val ≠ a := fun h => hr (Fin.ext h)
      by_cases hlt : r.val < a
      · rw [hfa r.val hlt, alg_mul_zero_left]; rfl
      · rw [hgb (a + b - r.val) (by omega), alg_mul_zero_right]; rfl
  -- 4-case parity split on (m1 % 2, m2 % 2)
  by_cases he1 : m1 % 2 = 0 <;> by_cases he2 : m2 % 2 = 0
  · -- Case 1: Even × Even (m1 = 2*r1, m2 = 2*r2)
    let r1 := m1 / 2; let r2 := m2 / 2
    simp only [he1, ↓reduceIte] at hm1
    simp only [he2, ↓reduceIte] at hm2
    have h1 := hfst_zero (r1 + r2)
    have hpp : vecCoeff K Rpp (r1 + r2) = A.mul (vecCoeff K p1 r1) (vecCoeff K p2 r2) := by
      rw [hRpp_c]
      exact hconv_single _ _ r1 r2 (fun r hr => hp1_lt r (by omega)) (fun s hs => hp2_lt s (by omega))
    have hqq : (match r1 + r2 with | 0 => vecZero K d | r + 1 => vecCoeff K Rqq r) = vecZero K d := by
      cases hr : r1 + r2 with
      | zero => rfl
      | succ r =>
        dsimp only
        rw [hRqq_c]
        apply hconv_zero
        intro i hi
        by_cases hi1 : i < r1
        · exact Or.inl (hq1_lt i (by omega))
        · right; rw [hTq2_c, hq2_lt (r - i) (by omega)]
          have h2 := θ.f_smul K.zero (vecZero K d)
          have hz0 : vecSmul K K.zero (vecZero K d) = vecZero K d := by funext k; exact k_zero_mul K _
          rw [hz0] at h2; rw [h2]; funext k; exact k_zero_mul K _
    rw [hpp, hqq, vecAdd_zero_right] at h1
    exact hmul_nz _ _ hm1 hm2 h1
  · -- Case 2: Even × Odd (m1 = 2*r1, m2 = 2*s2 + 1)
    let r1 := m1 / 2; let s2 := m2 / 2
    simp only [he1, ↓reduceIte] at hm1
    simp only [he2, ↓reduceIte] at hm2
    have h1 := hsnd_zero (r1 + s2)
    have hpq : vecCoeff K Rpq (r1 + s2) = A.mul (vecCoeff K p1 r1) (vecCoeff K q2 s2) := by
      rw [hRpq_c]
      exact hconv_single _ _ r1 s2 (fun r hr => hp1_lt r (by omega)) (fun s hs => hq2_lt s (by omega))
    have hqp : vecCoeff K Rqp (r1 + s2) = vecZero K d := by
      rw [hRqp_c]
      apply hconv_zero
      intro i hi
      by_cases hi1 : i < r1
      · exact Or.inl (hq1_lt i (by omega))
      · right; rw [hTp2_c, hp2_lt (r1 + s2 - i) (by omega)]
        have h2 := θ.f_smul K.zero (vecZero K d)
        have hz0 : vecSmul K K.zero (vecZero K d) = vecZero K d := by funext k; exact k_zero_mul K _
        rw [hz0] at h2; rw [h2]; funext k; exact k_zero_mul K _
    rw [hpq, hqp, vecAdd_zero_right] at h1
    exact hmul_nz _ _ hm1 hm2 h1
  · -- Case 3: Odd × Even (m1 = 2*s1 + 1, m2 = 2*r2)
    let s1 := m1 / 2; let r2 := m2 / 2
    simp only [he1, ↓reduceIte] at hm1
    simp only [he2, ↓reduceIte] at hm2
    have h1 := hsnd_zero (s1 + r2)
    have hqp : vecCoeff K Rqp (s1 + r2) = A.mul (vecCoeff K q1 s1) (θ.f (vecCoeff K p2 r2)) := by
      rw [hRqp_c]
      have h2 := hconv_single (vecCoeff K q1) (vecCoeff K Tp2) s1 r2
        (fun s hs => hq1_lt s (by omega))
        (fun r hr => by
          rw [hTp2_c, hp2_lt r (by omega)]
          have h3 := θ.f_smul K.zero (vecZero K d)
          have hz0 : vecSmul K K.zero (vecZero K d) = vecZero K d := by funext k; exact k_zero_mul K _
          rw [hz0] at h3; rw [h3]; funext k; exact k_zero_mul K _)
      rw [hTp2_c] at h2
      exact h2
    have hpq : vecCoeff K Rpq (s1 + r2) = vecZero K d := by
      rw [hRpq_c]
      apply hconv_zero
      intro i hi
      by_cases hi1 : i ≤ s1
      · exact Or.inl (hp1_lt i (by omega))
      · exact Or.inr (hq2_lt (s1 + r2 - i) (by omega))
    rw [hpq, hqp, vecAdd_zero_left] at h1
    exact hmul_nz _ _ hm1 (hθ_nz _ hm2) h1
  · -- Case 4: Odd × Odd (m1 = 2*s1 + 1, m2 = 2*s2 + 1)
    let s1 := m1 / 2; let s2 := m2 / 2
    simp only [he1, ↓reduceIte] at hm1
    simp only [he2, ↓reduceIte] at hm2
    have h1 := hfst_zero (s1 + s2 + 1)
    have hpp : vecCoeff K Rpp (s1 + s2 + 1) = vecZero K d := by
      rw [hRpp_c]
      apply hconv_zero
      intro i hi
      by_cases hi1 : i ≤ s1
      · exact Or.inl (hp1_lt i (by omega))
      · exact Or.inr (hp2_lt (s1 + s2 + 1 - i) (by omega))
    have hqq : vecCoeff K Rqq (s1 + s2) = A.mul (vecCoeff K q1 s1) (θ.f (vecCoeff K q2 s2)) := by
      rw [hRqq_c]
      have h2 := hconv_single (vecCoeff K q1) (vecCoeff K Tq2) s1 s2
        (fun s hs => hq1_lt s (by omega))
        (fun r hr => by
          rw [hTq2_c, hq2_lt r (by omega)]
          have h3 := θ.f_smul K.zero (vecZero K d)
          have hz0 : vecSmul K K.zero (vecZero K d) = vecZero K d := by funext k; exact k_zero_mul K _
          rw [hz0] at h3; rw [h3]; funext k; exact k_zero_mul K _)
      rw [hTq2_c] at h2
      exact h2
    simp only [hpp, hqq, vecAdd_zero_left] at h1
    exact hmul_nz _ _ hm1 (hθ_nz _ hm2) h1

/-! ## Section 5B: Explicit degree-4 biquaternion division algebra `(-1, -1)_{F2} ⊗ (x, y)_{F2}` -/

private noncomputable abbrev fieldF1 : FieldS := ratFunc ratQ
private noncomputable abbrev fieldF2 : FieldS := ratFunc fieldF1

private lemma fieldF1_two_ne_zero : fieldF1.add fieldF1.one fieldF1.one ≠ fieldF1.zero :=
  rf_two_ne_zero ratQ ratQ_two_ne_zero

private lemma fieldF2_two_ne_zero : fieldF2.add fieldF2.one fieldF2.one ≠ fieldF2.zero :=
  rf_two_ne_zero fieldF1 fieldF1_two_ne_zero

private def idAutoHam : AlgAuto2 ratQ 4 hamAlg where
  f := id
  f_add := fun _ _ => rfl
  f_smul := fun _ _ => rfl
  f_mul := fun _ _ => rfl
  f_one := rfl
  f_invol := fun _ => rfl

private lemma extAutoFn_idAutoHam (x : Fin 4 → fieldF1.Carrier) :
    extAutoFn ratQ idAutoHam x = x := by
  funext k; simp only [extAutoFn, idAutoHam, id]
  rw [kSum_single fieldF1 _ k]
  · simp only [stdBasis, ↓reduceIte, rfConst_one, k_mul_one]
  · intro i hi
    have hne : k ≠ i := fun h => hi h.symm
    simp only [stdBasis, hne, ↓reduceIte, rfConst_zero, k_mul_zero]

/-- Intermediate 8-dimensional algebra `E1 = (-1, -1)_{F1}[α] / (α² - x)` over `F1 = Q(x)`. -/
private noncomputable def algE1 : FinDimAlg fieldF1 (4 + 4) :=
  twistedAlg ratQ 4 hamAlg idAutoHam

private lemma algE1_noZeroDiv :
    ∀ x y : Fin (4 + 4) → fieldF1.Carrier, algE1.mul x y = vecZero fieldF1 (4 + 4) →
      x = vecZero fieldF1 (4 + 4) ∨ y = vecZero fieldF1 (4 + 4) :=
  twistedAlg_noZeroDiv ratQ 4 hamAlg idAutoHam hamAlg_noZeroDiv

/-- Automorphism `θ1(u + v α) = u - v α` of `E1`. -/
private noncomputable def autoTheta1Fn (x : Fin (4 + 4) → fieldF1.Carrier) : Fin (4 + 4) → fieldF1.Carrier :=
  joinHalf (d := 4) (fstHalf (d := 4) x) (vecNeg fieldF1 (sndHalf (d := 4) x))

private lemma vecNeg_add (K : FieldS) {d : Nat} (x y : Fin d → K.Carrier) :
    vecNeg K (vecAdd K x y) = vecAdd K (vecNeg K x) (vecNeg K y) := by
  funext k; exact k_neg_add K _ _

private lemma vecNeg_smul (K : FieldS) {d : Nat} (c : K.Carrier) (x : Fin d → K.Carrier) :
    vecNeg K (vecSmul K c x) = vecSmul K c (vecNeg K x) := by
  funext k; exact (k_mul_neg K _ _).symm

private lemma vecNeg_neg (K : FieldS) {d : Nat} (x : Fin d → K.Carrier) :
    vecNeg K (vecNeg K x) = x := by
  funext k; exact k_neg_neg K _

private lemma vecNeg_zero (K : FieldS) {d : Nat} :
    vecNeg K (vecZero K d) = vecZero K d := by
  funext k; exact k_neg_zero K

private noncomputable def autoTheta1 : AlgAuto2 fieldF1 (4 + 4) algE1 where
  f := autoTheta1Fn
  f_add := fun x y => by
    simp only [autoTheta1Fn, joinHalf_vecAdd]
    have hfst : fstHalf (d := 4) (vecAdd fieldF1 x y) = vecAdd fieldF1 (fstHalf (d := 4) x) (fstHalf (d := 4) y) := rfl
    have hsnd : sndHalf (d := 4) (vecAdd fieldF1 x y) = vecAdd fieldF1 (sndHalf (d := 4) x) (sndHalf (d := 4) y) := rfl
    rw [hfst, hsnd, vecNeg_add]
  f_smul := fun c x => by
    simp only [autoTheta1Fn, joinHalf_vecSmul]
    have hfst : fstHalf (d := 4) (vecSmul fieldF1 c x) = vecSmul fieldF1 c (fstHalf (d := 4) x) := rfl
    have hsnd : sndHalf (d := 4) (vecSmul fieldF1 c x) = vecSmul fieldF1 c (sndHalf (d := 4) x) := rfl
    rw [hfst, hsnd, vecNeg_smul]
  f_mul := fun x y => by
    show autoTheta1Fn (twistedMul ratQ 4 hamAlg idAutoHam x y) =
         twistedMul ratQ 4 hamAlg idAutoHam (autoTheta1Fn x) (autoTheta1Fn y)
    simp only [autoTheta1Fn, twistedMul, fstHalf_joinHalf, sndHalf_joinHalf]
    change joinHalf
      (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf x) (fstHalf y))
        (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (sndHalf x) (extAutoFn ratQ idAutoHam (sndHalf y)))))
      (vecNeg fieldF1 (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf x) (sndHalf y))
        ((extAlg ratQ 4 hamAlg).mul (sndHalf x) (extAutoFn ratQ idAutoHam (fstHalf y))))) =
      joinHalf
      (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf x) (fstHalf y))
        (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (vecNeg fieldF1 (sndHalf x))
          (extAutoFn ratQ idAutoHam (vecNeg fieldF1 (sndHalf y))))))
      (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf x) (vecNeg fieldF1 (sndHalf y)))
        ((extAlg ratQ 4 hamAlg).mul (vecNeg fieldF1 (sndHalf x)) (extAutoFn ratQ idAutoHam (fstHalf y))))
    simp only [extAutoFn_idAutoHam, alg_mul_neg_left, alg_mul_neg_right, vecNeg_neg, vecNeg_add]
  f_one := by
    simp only [autoTheta1Fn, algE1, twistedAlg, fstHalf_joinHalf, sndHalf_joinHalf, vecNeg_zero]
  f_invol := fun x => by
    simp only [autoTheta1Fn, fstHalf_joinHalf, sndHalf_joinHalf, vecNeg_neg, joinHalf_eta]

/-- Degree-4 biquaternion algebra `E2 = (-1, -1)_{F2} ⊗ (x, y)_{F2}` of dimension 16 over `F2 = Q(x)(y)`. -/
private noncomputable def algE2 : FinDimAlg fieldF2 (8 + 8) :=
  twistedAlg fieldF1 (4 + 4) algE1 autoTheta1

private lemma algE2_div : IsDivision fieldF2 16 algE2 :=
  div_of_no_zero_divisors fieldF2 algE2
    (fun x y hx hy h0 => (twistedAlg_noZeroDiv fieldF1 (4 + 4) algE1 autoTheta1 algE1_noZeroDiv x y h0).elim hx hy)

private lemma extAutoFn_autoTheta1 (x : Fin (4 + 4) → fieldF2.Carrier) :
    extAutoFn fieldF1 autoTheta1 x =
      joinHalf (d := 4) (fstHalf (d := 4) x) (vecNeg fieldF2 (sndHalf (d := 4) x)) := by
  funext k; simp only [extAutoFn]
  rw [kSum_single fieldF2 _ k]
  · simp only [autoTheta1, autoTheta1Fn, joinHalf, fstHalf, sndHalf, vecNeg, stdBasis]
    by_cases hk : k.val < 4
    · simp only [hk, ↓reduceDIte, ↓reduceIte, rfConst_one, k_mul_one]
    · simp only [hk, ↓reduceDIte]
      have hidx : (⟨4 + (k.val - 4), by have := k.isLt; omega⟩ : Fin 8) = k := by
        ext; dsimp only; omega
      rw [hidx]; simp only [↓reduceIte, rfConst_neg, rfConst_one, k_mul_neg, k_mul_one]
  · intro i hi
    have h0 : autoTheta1.f (stdBasis fieldF1 i) k = fieldF1.zero := by
      simp only [autoTheta1, autoTheta1Fn, joinHalf, fstHalf, sndHalf, vecNeg, stdBasis]
      by_cases hk : k.val < 4
      · simp only [hk, ↓reduceDIte]
        have hne : (⟨k.val, by omega⟩ : Fin 8) ≠ i := fun h => hi (by ext; exact (congrArg Fin.val h).symm)
        simp only [hne, ↓reduceIte]
      · simp only [hk, ↓reduceDIte]
        have hne : (⟨4 + (k.val - 4), by have := k.isLt; omega⟩ : Fin 8) ≠ i := fun h => hi (by
          ext; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        simp only [hne, ↓reduceIte, k_neg_zero]
    rw [h0, rfConst_zero, k_mul_zero]

private lemma algE2_central : IsCentral fieldF2 16 algE2 := by
  intro z hz
  have h2_cancel : ∀ a : fieldF2.Carrier, a = fieldF2.neg a → a = fieldF2.zero := fun a ha => by
    have hsum : fieldF2.mul (fieldF2.add fieldF2.one fieldF2.one) a = fieldF2.zero := by
      rw [k_right_distrib, fieldF2.one_mul]
      rw [show fieldF2.add a a = fieldF2.add (fieldF2.neg a) a from congrArg (fun x => fieldF2.add x a) ha]
      exact k_neg_add_cancel fieldF2 a
    exact Classical.byContradiction (fun ha0 => k_mul_ne_zero fieldF2 fieldF2_two_ne_zero ha0 hsum)
  -- Step 1: Commuting with β = (0, 1) forces Θ1(fstHalf z) = fstHalf z, so coords 4..7 of z vanish.
  have hβ := hz (joinHalf (d := 8) (vecZero fieldF2 8) (extAlg fieldF1 8 algE1).one)
  have hβ_snd := congrArg (sndHalf (d := 8)) hβ
  have hu_fix : fstHalf (d := 8) z = extAutoFn fieldF1 autoTheta1 (fstHalf (d := 8) z) := by
    change sndHalf (d := 8) (twistedMul fieldF1 8 algE1 autoTheta1 z (joinHalf (d := 8) (vecZero fieldF2 8) (extAlg fieldF1 8 algE1).one)) =
           sndHalf (d := 8) (twistedMul fieldF1 8 algE1 autoTheta1 (joinHalf (d := 8) (vecZero fieldF2 8) (extAlg fieldF1 8 algE1).one) z) at hβ_snd
    simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf,
               (extAlg fieldF1 8 algE1).mul_one, (extAlg fieldF1 8 algE1).one_mul,
               alg_mul_zero_left] at hβ_snd
    have hΘ0 : (extAuto fieldF1 8 algE1 autoTheta1).f (vecZero fieldF2 8) = vecZero fieldF2 8 := by
      show extAutoFn fieldF1 autoTheta1 (vecZero fieldF2 8) = vecZero fieldF2 8
      rw [extAutoFn_autoTheta1]; funext k; simp only [joinHalf, fstHalf, sndHalf, vecNeg, vecZero]
      split
      · rfl
      · exact k_neg_zero fieldF2
    rw [hΘ0, alg_mul_zero_right, vecAdd_zero_right, vecAdd_zero_left] at hβ_snd
    exact hβ_snd
  have hu_snd_zero : sndHalf (d := 4) (fstHalf (d := 8) z) = vecZero fieldF2 4 := by
    funext r
    have hr := congrFun (congrArg (sndHalf (d := 4)) hu_fix) r
    rw [extAutoFn_autoTheta1, sndHalf_joinHalf] at hr
    exact h2_cancel _ hr
  -- Step 2: Commuting with α = (rfConst α1, 0) forces sndHalf z = 0.
  let α1 : Fin 8 → fieldF1.Carrier := joinHalf (d := 4) (vecZero fieldF1 4) (extAlg ratQ 4 hamAlg).one
  let α2 : Fin 8 → fieldF2.Carrier := fun i => rfConst fieldF1 (α1 i)
  have hα := hz (joinHalf (d := 8) α2 (vecZero fieldF2 8))
  have hα_snd := congrArg (sndHalf (d := 8)) hα
  have hv_zero : sndHalf (d := 8) z = vecZero fieldF2 8 := by
    change sndHalf (d := 8) (twistedMul fieldF1 8 algE1 autoTheta1 z (joinHalf (d := 8) α2 (vecZero fieldF2 8))) =
           sndHalf (d := 8) (twistedMul fieldF1 8 algE1 autoTheta1 (joinHalf (d := 8) α2 (vecZero fieldF2 8)) z) at hα_snd
    simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf,
               alg_mul_zero_right, alg_mul_zero_left, vecAdd_zero_left, vecAdd_zero_right] at hα_snd
    have hΘα : (extAuto fieldF1 8 algE1 autoTheta1).f α2 = vecNeg fieldF2 α2 := by
      show extAutoFn fieldF1 autoTheta1 α2 = vecNeg fieldF2 α2
      rw [extAutoFn_rfConst]
      funext k
      have h1 : autoTheta1.f α1 = vecNeg fieldF1 α1 := by
        simp only [autoTheta1, autoTheta1Fn, α1, fstHalf_joinHalf, sndHalf_joinHalf]
        funext i; simp only [joinHalf, vecNeg, vecZero]
        split
        · exact (k_neg_zero fieldF1).symm
        · rfl
      rw [h1]; exact rfConst_neg fieldF1 (α1 k)
    have hα_cent : ∀ w : Fin 8 → fieldF2.Carrier,
        (extAlg fieldF1 8 algE1).mul w α2 = (extAlg fieldF1 8 algE1).mul α2 w := by
      have hα1_cent : ∀ u : Fin 8 → fieldF1.Carrier, algE1.mul u α1 = algE1.mul α1 u := by
        intro u
        change twistedMul ratQ 4 hamAlg idAutoHam u α1 = twistedMul ratQ 4 hamAlg idAutoHam α1 u
        simp only [twistedMul, α1, fstHalf_joinHalf, sndHalf_joinHalf]
        change joinHalf
          (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf u) (vecZero fieldF1 4))
            (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (sndHalf u) (extAutoFn ratQ idAutoHam (extAlg ratQ 4 hamAlg).one))))
          (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf u) (extAlg ratQ 4 hamAlg).one)
            ((extAlg ratQ 4 hamAlg).mul (sndHalf u) (extAutoFn ratQ idAutoHam (vecZero fieldF1 4)))) =
          joinHalf
          (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (vecZero fieldF1 4) (fstHalf u))
            (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (extAlg ratQ 4 hamAlg).one (extAutoFn ratQ idAutoHam (sndHalf u)))))
          (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (vecZero fieldF1 4) (sndHalf u))
            ((extAlg ratQ 4 hamAlg).mul (extAlg ratQ 4 hamAlg).one (extAutoFn ratQ idAutoHam (fstHalf u))))
        simp only [extAutoFn_idAutoHam, (extAlg ratQ 4 hamAlg).mul_one, (extAlg ratQ 4 hamAlg).one_mul,
                   alg_mul_zero_left, alg_mul_zero_right, vecAdd_zero_left, vecAdd_zero_right]
      intro w
      conv => lhs; rw [vec_expand fieldF2 w]
      conv => rhs; rw [vec_expand fieldF2 w]
      rw [alg_mul_linComb_left, alg_mul_linComb_right]
      congr 1; funext i
      have hstd : stdBasis fieldF2 i = fun r => rfConst fieldF1 (stdBasis fieldF1 i r) := by
        funext r; simp only [stdBasis]; split
        · exact (rfConst_one fieldF1).symm
        · exact (rfConst_zero fieldF1).symm
      change extMul fieldF1 algE1 (stdBasis fieldF2 i) α2 = extMul fieldF1 algE1 α2 (stdBasis fieldF2 i)
      rw [hstd, extMul_rfConst, extMul_rfConst, hα1_cent]
    rw [hΘα, alg_mul_neg_right, hα_cent (sndHalf (d := 8) z)] at hα_snd
    have hαv0 : (extAlg fieldF1 8 algE1).mul α2 (sndHalf (d := 8) z) = vecZero fieldF2 8 := by
      funext k; exact h2_cancel _ (congrFun hα_snd k).symm
    have hαsq : (extAlg fieldF1 8 algE1).mul α2 α2 =
        vecSmul fieldF2 (rfConst fieldF1 (rfT ratQ)) (extAlg fieldF1 8 algE1).one := by
      have hα1sq : algE1.mul α1 α1 = vecSmul fieldF1 (rfT ratQ) algE1.one := by
        change twistedMul ratQ 4 hamAlg idAutoHam α1 α1 = _
        simp only [twistedMul, α1, fstHalf_joinHalf, sndHalf_joinHalf]
        change joinHalf
          (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (vecZero fieldF1 4) (vecZero fieldF1 4))
            (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (extAlg ratQ 4 hamAlg).one
              (extAutoFn ratQ idAutoHam (extAlg ratQ 4 hamAlg).one))))
          (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (vecZero fieldF1 4) (extAlg ratQ 4 hamAlg).one)
            ((extAlg ratQ 4 hamAlg).mul (extAlg ratQ 4 hamAlg).one (extAutoFn ratQ idAutoHam (vecZero fieldF1 4)))) = _
        simp only [extAutoFn_idAutoHam, (extAlg ratQ 4 hamAlg).mul_one,
                   alg_mul_zero_right, vecAdd_zero_left, vecAdd_zero_right]
        change joinHalf (vecSmul fieldF1 (rfT ratQ) (extAlg ratQ 4 hamAlg).one) (vecZero fieldF1 4) =
               vecSmul fieldF1 (rfT ratQ) (joinHalf (extAlg ratQ 4 hamAlg).one (vecZero fieldF1 4))
        rw [joinHalf_vecSmul, vecSmul_zero]
      change extMul fieldF1 algE1 α2 α2 = _
      rw [extMul_rfConst, hα1sq]
      funext k; exact rfConst_mul fieldF1 (rfT ratQ) (algE1.one k)
    have htv0 : vecSmul fieldF2 (rfConst fieldF1 (rfT ratQ)) (sndHalf (d := 8) z) = vecZero fieldF2 8 := by
      calc vecSmul fieldF2 (rfConst fieldF1 (rfT ratQ)) (sndHalf (d := 8) z)
          = (extAlg fieldF1 8 algE1).mul (vecSmul fieldF2 (rfConst fieldF1 (rfT ratQ)) (extAlg fieldF1 8 algE1).one) (sndHalf (d := 8) z) := by
            rw [(extAlg fieldF1 8 algE1).mul_smul_left, (extAlg fieldF1 8 algE1).one_mul]
        _ = (extAlg fieldF1 8 algE1).mul ((extAlg fieldF1 8 algE1).mul α2 α2) (sndHalf (d := 8) z) := by rw [hαsq]
        _ = (extAlg fieldF1 8 algE1).mul α2 ((extAlg fieldF1 8 algE1).mul α2 (sndHalf (d := 8) z)) := (extAlg fieldF1 8 algE1).mul_assoc _ _ _
        _ = (extAlg fieldF1 8 algE1).mul α2 (vecZero fieldF2 8) := by rw [hαv0]
        _ = vecZero fieldF2 8 := alg_mul_zero_right fieldF2 (extAlg fieldF1 8 algE1) α2
    have ht_nz : rfConst fieldF1 (rfT ratQ) ≠ fieldF2.zero := by
      intro h0
      rw [← rfConst_zero fieldF1] at h0
      have ht1 : rfT ratQ = fieldF1.zero := rfConst_inj fieldF1 h0
      have h1 := (rfOfPoly_eq_zero_iff ratQ [ratQ.zero, ratQ.one]).mp ht1 1
      exact ratQ.zero_ne_one h1.symm
    funext k
    exact Classical.byContradiction (fun hk => k_mul_ne_zero fieldF2 ht_nz hk (congrFun htv0 k))
  -- Step 3: Now z = ((u0, 0), 0). Commuting with i and j in H kills u0_1, u0_2, u0_3.
  have hemb_mul : ∀ a b : Fin 4,
      (extAlg fieldF1 8 algE1).mul (stdBasis fieldF2 ⟨a.val, by omega⟩) (stdBasis fieldF2 ⟨b.val, by omega⟩) =
      fun k : Fin 8 => if h : k.val < 4 then
        rfConst fieldF1 (rfConst ratQ (hamAlg.mul (stdBasis ratQ a) (stdBasis ratQ b) ⟨k.val, h⟩))
      else fieldF2.zero := by
    intro a b
    have hstd8 : ∀ r : Fin 4,
        stdBasis fieldF2 (⟨r.val, by omega⟩ : Fin 8) =
        fun s : Fin 8 => rfConst fieldF1 (joinHalf (d := 4) (fun t => rfConst ratQ (stdBasis ratQ r t)) (vecZero fieldF1 4) s) := by
      intro r; funext s; simp only [stdBasis, joinHalf, vecZero]
      by_cases hs : s.val < 4
      · simp only [hs, ↓reduceDIte]
        by_cases hsr : s.val = r.val
        · have he1 : s = ⟨r.val, by omega⟩ := Fin.ext hsr
          simp only [he1, ↓reduceIte, rfConst_one]
        · have he1 : s ≠ ⟨r.val, by omega⟩ := fun h => hsr (congrArg Fin.val h)
          have he2 : (⟨s.val, hs⟩ : Fin 4) ≠ r := fun h => hsr (congrArg Fin.val h)
          simp only [he1, he2, ↓reduceIte, rfConst_zero]
      · simp only [hs, ↓reduceDIte]
        have he1 : s ≠ ⟨r.val, by omega⟩ := fun h => hs (by have := congrArg Fin.val h; dsimp only at this; omega)
        simp only [he1, ↓reduceIte, rfConst_zero]
    change extMul fieldF1 algE1 _ _ = _
    rw [hstd8 a, hstd8 b, extMul_rfConst]
    have hE1mul : algE1.mul (joinHalf (d := 4) (fun t => rfConst ratQ (stdBasis ratQ a t)) (vecZero fieldF1 4))
                            (joinHalf (d := 4) (fun t => rfConst ratQ (stdBasis ratQ b t)) (vecZero fieldF1 4)) =
        joinHalf (d := 4) (fun t => rfConst ratQ (hamAlg.mul (stdBasis ratQ a) (stdBasis ratQ b) t)) (vecZero fieldF1 4) := by
      change twistedMul ratQ 4 hamAlg idAutoHam _ _ = _
      simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf]
      change joinHalf
        (vecAdd fieldF1 (extMul ratQ hamAlg (fun t => rfConst ratQ (stdBasis ratQ a t)) (fun t => rfConst ratQ (stdBasis ratQ b t)))
          (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (vecZero fieldF1 4) (extAutoFn ratQ idAutoHam (vecZero fieldF1 4)))))
        (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul _ (vecZero fieldF1 4))
          ((extAlg ratQ 4 hamAlg).mul (vecZero fieldF1 4) _)) = _
      rw [extMul_rfConst, alg_mul_zero_left, alg_mul_zero_right, alg_mul_zero_left,
          vecSmul_zero, vecAdd_zero_right, vecAdd_zero_right]
    rw [hE1mul]
    funext k; simp only [joinHalf, vecZero]
    split
    · rfl
    · exact rfConst_zero fieldF1
  let u0 : Fin 4 → fieldF2.Carrier := fstHalf (d := 4) (fstHalf (d := 8) z)
  have hu_eq : fstHalf (d := 8) z = linComb fieldF2 (fun a : Fin 4 => stdBasis fieldF2 ⟨a.val, by omega⟩) u0 := by
    funext k
    by_cases hk : k.val < 4
    · simp only [linComb]
      rw [kSum_single fieldF2 _ ⟨k.val, hk⟩]
      · simp only [stdBasis, ↓reduceIte, k_mul_one, u0, fstHalf]
      · intro a ha
        have hne : k ≠ ⟨a.val, by omega⟩ := fun h => ha (Fin.ext (congrArg Fin.val h).symm)
        simp only [stdBasis, hne, ↓reduceIte, k_mul_zero]
    · have hk0 : fstHalf (d := 8) z k = fieldF2.zero := by
        have h1 := congrFun hu_snd_zero ⟨k.val - 4, by have := k.isLt; omega⟩
        dsimp only [sndHalf, vecZero] at h1
        have hidx : (⟨4 + (k.val - 4), by have := k.isLt; omega⟩ : Fin 8) = k := by
          ext; dsimp only; omega
        rw [hidx] at h1; exact h1
      rw [hk0]; simp only [linComb]; symm; rw [← kSum_zero fieldF2]
      apply kSum_congr fieldF2; intro a
      have hne : k ≠ ⟨a.val, by omega⟩ := fun h => hk (by have := congrArg Fin.val h; dsimp only at this; omega)
      simp only [stdBasis, hne, ↓reduceIte, k_mul_zero]
  have hcomm_H : ∀ b : Fin 4,
      (extAlg fieldF1 8 algE1).mul (fstHalf (d := 8) z) (stdBasis fieldF2 ⟨b.val, by omega⟩) =
      (extAlg fieldF1 8 algE1).mul (stdBasis fieldF2 ⟨b.val, by omega⟩) (fstHalf (d := 8) z) := by
    intro b
    have h1 := congrArg (fstHalf (d := 8)) (hz (joinHalf (d := 8) (stdBasis fieldF2 ⟨b.val, by omega⟩) (vecZero fieldF2 8)))
    change fstHalf (d := 8) (twistedMul fieldF1 8 algE1 autoTheta1 z (joinHalf (d := 8) (stdBasis fieldF2 ⟨b.val, by omega⟩) (vecZero fieldF2 8))) =
           fstHalf (d := 8) (twistedMul fieldF1 8 algE1 autoTheta1 (joinHalf (d := 8) (stdBasis fieldF2 ⟨b.val, by omega⟩) (vecZero fieldF2 8)) z) at h1
    simp only [twistedMul, fstHalf_joinHalf, sndHalf_joinHalf, hv_zero,
               alg_mul_zero_left, vecSmul_zero, vecAdd_zero_right] at h1
    exact h1
  have hmul_eval : ∀ (b c : Fin 4),
      (extAlg fieldF1 8 algE1).mul (fstHalf (d := 8) z) (stdBasis fieldF2 ⟨b.val, by omega⟩) ⟨c.val, by omega⟩ =
        kSum fieldF2 (fun a : Fin 4 => fieldF2.mul (u0 a)
          (rfConst fieldF1 (rfConst ratQ (hamAlg.mul (stdBasis ratQ a) (stdBasis ratQ b) c)))) ∧
      (extAlg fieldF1 8 algE1).mul (stdBasis fieldF2 ⟨b.val, by omega⟩) (fstHalf (d := 8) z) ⟨c.val, by omega⟩ =
        kSum fieldF2 (fun a : Fin 4 => fieldF2.mul (u0 a)
          (rfConst fieldF1 (rfConst ratQ (hamAlg.mul (stdBasis ratQ b) (stdBasis ratQ a) c)))) := by
    intro b c
    constructor
    · conv => lhs; rw [hu_eq]
      rw [alg_mul_linComb_left]; simp only [linComb]
      apply kSum_congr fieldF2; intro a
      rw [hemb_mul a b]; simp only [c.isLt, ↓reduceDIte]
    · conv => lhs; rw [hu_eq]
      rw [alg_mul_linComb_right]; simp only [linComb]
      apply kSum_congr fieldF2; intro a
      rw [hemb_mul b a]; simp only [c.isLt, ↓reduceDIte]
  have hbasis_eval : ∀ (a b c : Fin 4),
      hamAlg.mul (stdBasis ratQ a) (stdBasis ratQ b) c = hamBasisMul a b c := fun a b c =>
    congrFun (hamMul_stdBasis a b) c
  have hu2 : u0 ⟨2, by decide⟩ = fieldF2.zero := by
    have hc := congrFun (hcomm_H ⟨1, by decide⟩) ⟨3, by decide⟩
    rw [(hmul_eval ⟨1, by decide⟩ ⟨3, by decide⟩).1, (hmul_eval ⟨1, by decide⟩ ⟨3, by decide⟩).2] at hc
    simp only [hbasis_eval, kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true, show ¬(3 : Nat) = 0 by decide,
               show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 2 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.one_mul, rfConst_zero, rfConst_one, rfConst_neg,
               fieldF2.zero_add, k_add_zero, k_mul_neg] at hc
    exact h2_cancel _ hc.symm
  have hu3 : u0 ⟨3, by decide⟩ = fieldF2.zero := by
    have hc := congrFun (hcomm_H ⟨1, by decide⟩) ⟨2, by decide⟩
    rw [(hmul_eval ⟨1, by decide⟩ ⟨2, by decide⟩).1, (hmul_eval ⟨1, by decide⟩ ⟨2, by decide⟩).2] at hc
    simp only [hbasis_eval, kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true, show ¬(2 : Nat) = 0 by decide,
               show ¬(2 : Nat) = 1 by decide, show ¬(2 : Nat) = 3 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.one_mul, rfConst_zero, rfConst_one, rfConst_neg,
               fieldF2.zero_add, k_mul_neg] at hc
    exact h2_cancel _ hc
  have hu1 : u0 ⟨1, by decide⟩ = fieldF2.zero := by
    have hc := congrFun (hcomm_H ⟨2, by decide⟩) ⟨3, by decide⟩
    rw [(hmul_eval ⟨2, by decide⟩ ⟨3, by decide⟩).1, (hmul_eval ⟨2, by decide⟩ ⟨3, by decide⟩).2] at hc
    simp only [hbasis_eval, kSum_fin4, hamBasisMul, hamIdx, hamSign, hamSignVal, stdBasis, vecSmul,
               Fin.mk.injEq, Bool.false_eq_true, show ¬(3 : Nat) = 0 by decide,
               show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 2 by decide, ↓reduceIte,
               k_mul_zero, k_mul_one, ratQ.one_mul, rfConst_zero, rfConst_one, rfConst_neg,
               fieldF2.zero_add, k_add_zero, k_mul_neg] at hc
    exact h2_cancel _ hc
  -- Step 4: Conclude z = u0 0 • algE2.one
  refine ⟨u0 ⟨0, by decide⟩, ?_⟩
  have hE2_one : algE2.one = stdBasis fieldF2 ⟨0, by decide⟩ := by
    funext k
    show joinHalf (d := 8) (fun i : Fin 8 => rfConst fieldF1 (joinHalf (d := 4) (fun r : Fin 4 => rfConst ratQ (stdBasis ratQ ⟨0, by decide⟩ r)) (vecZero fieldF1 4) i)) (vecZero fieldF2 8) k =
         stdBasis fieldF2 ⟨0, by decide⟩ k
    simp only [joinHalf, stdBasis, vecZero]
    by_cases hk8 : k.val < 8
    · simp only [hk8, ↓reduceDIte]
      by_cases hk4 : k.val < 4
      · simp only [hk4, ↓reduceDIte]
        by_cases hk0 : k.val = 0
        · have he1 : k = ⟨0, by decide⟩ := Fin.ext hk0
          have he2 : (⟨k.val, hk4⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext hk0
          rw [he2]; simp only [he1, ↓reduceIte, rfConst_one]
        · have he1 : k ≠ ⟨0, by decide⟩ := fun h => hk0 (congrArg Fin.val h)
          have he2 : (⟨k.val, hk4⟩ : Fin 4) ≠ ⟨0, by decide⟩ := fun h => hk0 (congrArg Fin.val h)
          simp only [he1, he2, ↓reduceIte, rfConst_zero]
      · simp only [hk4, ↓reduceDIte]
        have he1 : k ≠ ⟨0, by decide⟩ := fun h => hk4 (by have := congrArg Fin.val h; dsimp only at this; omega)
        simp only [he1, ↓reduceIte, rfConst_zero]
    · simp only [hk8, ↓reduceDIte]
      have he1 : k ≠ ⟨0, by decide⟩ := fun h => hk8 (by have := congrArg Fin.val h; dsimp only at this; omega)
      simp only [he1, ↓reduceIte]
  rw [hE2_one]
  funext k
  simp only [vecSmul, stdBasis]
  by_cases hk8 : k.val < 8
  · have hzk : z k = fstHalf (d := 8) z ⟨k.val, hk8⟩ := rfl
    rw [hzk]
    by_cases hk4 : k.val < 4
    · have hzk4 : fstHalf (d := 8) z ⟨k.val, hk8⟩ = u0 ⟨k.val, hk4⟩ := rfl
      rw [hzk4]
      rcases k with ⟨v, hv⟩
      dsimp only at hk4
      match v with
      | 0 => simp only [↓reduceIte, k_mul_one]
      | 1 => simp only [Fin.mk.injEq, show ¬(1 : Nat) = 0 by decide, ↓reduceIte, k_mul_zero, hu1]
      | 2 => simp only [Fin.mk.injEq, show ¬(2 : Nat) = 0 by decide, ↓reduceIte, k_mul_zero, hu2]
      | 3 => simp only [Fin.mk.injEq, show ¬(3 : Nat) = 0 by decide, ↓reduceIte, k_mul_zero, hu3]
    · have hk0 : fstHalf (d := 8) z ⟨k.val, hk8⟩ = fieldF2.zero := by
        have h1 := congrFun hu_snd_zero ⟨k.val - 4, by omega⟩
        dsimp only [sndHalf, vecZero] at h1
        have hidx : (⟨4 + (k.val - 4), by omega⟩ : Fin 8) = ⟨k.val, hk8⟩ := by ext; dsimp only; omega
        rw [hidx] at h1; exact h1
      have hne : k ≠ ⟨0, by decide⟩ := fun h => hk4 (by have := congrArg Fin.val h; dsimp only at this; omega)
      simp only [hne, ↓reduceIte, k_mul_zero, hk0]
  · have hzk : z k = sndHalf (d := 8) z ⟨k.val - 8, by have := k.isLt; omega⟩ := by
      dsimp only [sndHalf]; congr 1; ext; dsimp only; omega
    have hne : k ≠ ⟨0, by decide⟩ := fun h => hk8 (by have := congrArg Fin.val h; dsimp only at this; omega)
    rw [hzk, hv_zero]; simp only [hne, ↓reduceIte, k_mul_zero]; rfl

/-- Lifted quaternion conjugation `σ0` on `extAlg ratQ 4 hamAlg`. -/
private noncomputable def sigma0F1 (x : Fin 4 → fieldF1.Carrier) : Fin 4 → fieldF1.Carrier :=
  fun k => if k.val = 0 then x k else fieldF1.neg (x k)

private lemma sigma0F1_rfConst (u : Fin 4 → ratQ.Carrier) :
    sigma0F1 (fun i => rfConst ratQ (u i)) = fun k => rfConst ratQ (hamConj u k) := by
  funext k; simp only [sigma0F1, hamConj]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte]; exact (rfConst_neg ratQ (u k)).symm

private lemma sigma0F1_linComb {n : Nat} (v : Fin n → Fin 4 → fieldF1.Carrier)
    (c : Fin n → fieldF1.Carrier) :
    sigma0F1 (linComb fieldF1 v c) = linComb fieldF1 (fun i => sigma0F1 (v i)) c := by
  funext k; simp only [sigma0F1, linComb]
  split
  · rfl
  · rw [← kSum_neg]; apply kSum_congr fieldF1; intro i; exact (k_mul_neg fieldF1 _ _).symm

private lemma sigma0F1_mul (x y : Fin 4 → fieldF1.Carrier) :
    sigma0F1 ((extAlg ratQ 4 hamAlg).mul x y) =
      (extAlg ratQ 4 hamAlg).mul (sigma0F1 y) (sigma0F1 x) := by
  conv => lhs; rw [vec_expand fieldF1 x]
  conv => rhs; rw [vec_expand fieldF1 x]
  rw [alg_mul_linComb_left, sigma0F1_linComb, sigma0F1_linComb, alg_mul_linComb_right]
  congr 1; funext a
  conv => lhs; rw [vec_expand fieldF1 y]
  conv => rhs; rw [vec_expand fieldF1 y]
  rw [alg_mul_linComb_right, sigma0F1_linComb, sigma0F1_linComb, alg_mul_linComb_left]
  congr 1; funext b
  have hstd : ∀ r : Fin 4, stdBasis fieldF1 r = fun s => rfConst ratQ (stdBasis ratQ r s) := fun r => by
    funext s; simp only [stdBasis]; split
    · exact (rfConst_one ratQ).symm
    · exact (rfConst_zero ratQ).symm
  change sigma0F1 (extMul ratQ hamAlg (stdBasis fieldF1 a) (stdBasis fieldF1 b)) =
         extMul ratQ hamAlg (sigma0F1 (stdBasis fieldF1 b)) (sigma0F1 (stdBasis fieldF1 a))
  rw [hstd a, hstd b, extMul_rfConst, sigma0F1_rfConst, sigma0F1_rfConst, sigma0F1_rfConst,
      extMul_rfConst, hamConj_mul]

/-- Involution `σ1(u + v α) = σ0(u) + σ0(v) α` on `E1`. -/
private noncomputable def sigma1F1 (x : Fin (4 + 4) → fieldF1.Carrier) : Fin (4 + 4) → fieldF1.Carrier :=
  joinHalf (d := 4) (sigma0F1 (fstHalf (d := 4) x)) (sigma0F1 (sndHalf (d := 4) x))

private lemma sigma1F1_mul (x y : Fin (4 + 4) → fieldF1.Carrier) :
    sigma1F1 (algE1.mul x y) = algE1.mul (sigma1F1 y) (sigma1F1 x) := by
  show sigma1F1 (twistedMul ratQ 4 hamAlg idAutoHam x y) =
       twistedMul ratQ 4 hamAlg idAutoHam (sigma1F1 y) (sigma1F1 x)
  have hs0_add : ∀ a b, sigma0F1 (vecAdd fieldF1 a b) = vecAdd fieldF1 (sigma0F1 a) (sigma0F1 b) := fun a b => by
    funext k; simp only [sigma0F1, vecAdd]; split
    · rfl
    · exact k_neg_add fieldF1 _ _
  have hs0_smul : ∀ c a, sigma0F1 (vecSmul fieldF1 c a) = vecSmul fieldF1 c (sigma0F1 a) := fun c a => by
    funext k; simp only [sigma0F1, vecSmul]; split
    · rfl
    · exact (k_mul_neg fieldF1 _ _).symm
  simp only [sigma1F1, twistedMul, fstHalf_joinHalf, sndHalf_joinHalf]
  change joinHalf
    (sigma0F1 (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf x) (fstHalf y))
      (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (sndHalf x) (extAutoFn ratQ idAutoHam (sndHalf y))))))
    (sigma0F1 (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (fstHalf x) (sndHalf y))
      ((extAlg ratQ 4 hamAlg).mul (sndHalf x) (extAutoFn ratQ idAutoHam (fstHalf y))))) =
    joinHalf
    (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (sigma0F1 (fstHalf y)) (sigma0F1 (fstHalf x)))
      (vecSmul fieldF1 (rfT ratQ) ((extAlg ratQ 4 hamAlg).mul (sigma0F1 (sndHalf y)) (extAutoFn ratQ idAutoHam (sigma0F1 (sndHalf x))))))
    (vecAdd fieldF1 ((extAlg ratQ 4 hamAlg).mul (sigma0F1 (fstHalf y)) (sigma0F1 (sndHalf x)))
      ((extAlg ratQ 4 hamAlg).mul (sigma0F1 (sndHalf y)) (extAutoFn ratQ idAutoHam (sigma0F1 (fstHalf x)))))
  simp only [extAutoFn_idAutoHam, hs0_add, hs0_smul, sigma0F1_mul]
  congr 1
  exact vecAdd_comm fieldF1 _ _

/-- Lifted involution `σ1` on `extAlg fieldF1 8 algE1`. -/
private noncomputable def sigma1F2 (x : Fin (4 + 4) → fieldF2.Carrier) : Fin (4 + 4) → fieldF2.Carrier :=
  fun k => if k.val = 0 ∨ k.val = 4 then x k else fieldF2.neg (x k)

private lemma sigma1F2_rfConst (u : Fin (4 + 4) → fieldF1.Carrier) :
    sigma1F2 (fun i => rfConst fieldF1 (u i)) = fun k => rfConst fieldF1 (sigma1F1 u k) := by
  funext k
  simp only [sigma1F2, sigma1F1, joinHalf, sigma0F1, fstHalf, sndHalf]
  by_cases hk4 : k.val < 4
  · simp only [hk4, ↓reduceDIte]
    by_cases hk0 : k.val = 0
    · simp only [hk0, true_or, ↓reduceIte]
      congr 2; ext; dsimp only; omega
    · have hne4 : ¬ (k.val = 4) := by omega
      simp only [hk0, hne4, or_self, ↓reduceIte]
      exact (rfConst_neg fieldF1 (u k)).symm
  · simp only [hk4, ↓reduceDIte]
    by_cases hk4e : k.val = 4
    · simp only [hk4e, or_true, ↓reduceIte]
      congr 2; ext; dsimp only; omega
    · have hne0 : ¬ (k.val = 0) := by omega
      have hsub : ¬ (k.val - 4 = 0) := by omega
      have hidx : (⟨4 + (k.val - 4), by have := k.isLt; omega⟩ : Fin 8) = k := by ext; dsimp only; omega
      simp only [hne0, hk4e, or_self, hsub, ↓reduceIte, hidx]
      exact (rfConst_neg fieldF1 (u k)).symm

private lemma sigma1F2_add (x y : Fin (4 + 4) → fieldF2.Carrier) :
    sigma1F2 (vecAdd fieldF2 x y) = vecAdd fieldF2 (sigma1F2 x) (sigma1F2 y) := by
  funext k; simp only [sigma1F2, vecAdd]; split
  · rfl
  · exact k_neg_add fieldF2 _ _

private lemma sigma1F2_smul (c : fieldF2.Carrier) (x : Fin (4 + 4) → fieldF2.Carrier) :
    sigma1F2 (vecSmul fieldF2 c x) = vecSmul fieldF2 c (sigma1F2 x) := by
  funext k; simp only [sigma1F2, vecSmul]; split
  · rfl
  · exact (k_mul_neg fieldF2 _ _).symm

private lemma sigma1F2_invol (x : Fin (4 + 4) → fieldF2.Carrier) :
    sigma1F2 (sigma1F2 x) = x := by
  funext k; simp only [sigma1F2]; split
  · rfl
  · exact k_neg_neg fieldF2 _

private lemma sigma1F2_linComb {n : Nat} (v : Fin n → Fin (4 + 4) → fieldF2.Carrier)
    (c : Fin n → fieldF2.Carrier) :
    sigma1F2 (linComb fieldF2 v c) = linComb fieldF2 (fun i => sigma1F2 (v i)) c := by
  funext k; simp only [sigma1F2, linComb]; split
  · rfl
  · rw [← kSum_neg]; apply kSum_congr fieldF2; intro i; exact (k_mul_neg fieldF2 _ _).symm

private lemma sigma1F2_mul (x y : Fin (4 + 4) → fieldF2.Carrier) :
    sigma1F2 ((extAlg fieldF1 (4 + 4) algE1).mul x y) =
      (extAlg fieldF1 (4 + 4) algE1).mul (sigma1F2 y) (sigma1F2 x) := by
  conv => lhs; rw [vec_expand fieldF2 x]
  conv => rhs; rw [vec_expand fieldF2 x]
  rw [alg_mul_linComb_left, sigma1F2_linComb, sigma1F2_linComb, alg_mul_linComb_right]
  congr 1; funext a
  conv => lhs; rw [vec_expand fieldF2 y]
  conv => rhs; rw [vec_expand fieldF2 y]
  rw [alg_mul_linComb_right, sigma1F2_linComb, sigma1F2_linComb, alg_mul_linComb_left]
  congr 1; funext b
  have hstd : ∀ r : Fin 8, stdBasis fieldF2 r = fun s => rfConst fieldF1 (stdBasis fieldF1 r s) := fun r => by
    funext s; simp only [stdBasis]; split
    · exact (rfConst_one fieldF1).symm
    · exact (rfConst_zero fieldF1).symm
  change sigma1F2 (extMul fieldF1 algE1 (stdBasis fieldF2 a) (stdBasis fieldF2 b)) =
         extMul fieldF1 algE1 (sigma1F2 (stdBasis fieldF2 b)) (sigma1F2 (stdBasis fieldF2 a))
  rw [hstd a, hstd b, extMul_rfConst, sigma1F2_rfConst, sigma1F2_rfConst, sigma1F2_rfConst,
      extMul_rfConst, sigma1F1_mul]

private lemma sigma1F2_comm_theta1 (x : Fin (4 + 4) → fieldF2.Carrier) :
    sigma1F2 ((extAuto fieldF1 (4 + 4) algE1 autoTheta1).f x) =
      (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f (sigma1F2 x) := by
  show sigma1F2 (extAutoFn fieldF1 autoTheta1 x) = extAutoFn fieldF1 autoTheta1 (sigma1F2 x)
  rw [extAutoFn_autoTheta1, extAutoFn_autoTheta1]
  funext k; simp only [sigma1F2, joinHalf, fstHalf, sndHalf, vecNeg]
  by_cases hk4 : k.val < 4
  · simp only [hk4, ↓reduceDIte]
  · simp only [hk4, ↓reduceDIte]
    have hidx : (⟨4 + (k.val - 4), by have := k.isLt; omega⟩ : Fin 8) = k := by ext; dsimp only; omega
    have hval : 4 + (k.val - 4) = k.val := by omega
    rw [hidx]; simp only [hval]
    split <;> rfl

/-- Symplectic involution `σ2(p + q β) = σ1(p) + Θ1(σ1(q)) β` on `E2`
    (`dim Sym = 6`, `dim Skew = 10`). -/
private noncomputable def sigma2 (x : Fin (8 + 8) → fieldF2.Carrier) : Fin (8 + 8) → fieldF2.Carrier :=
  joinHalf (d := 8) (sigma1F2 (fstHalf (d := 8) x))
    ((extAuto fieldF1 (4 + 4) algE1 autoTheta1).f (sigma1F2 (sndHalf (d := 8) x)))

private lemma sigma2_add (x y : Fin (8 + 8) → fieldF2.Carrier) :
    sigma2 (vecAdd fieldF2 x y) = vecAdd fieldF2 (sigma2 x) (sigma2 y) := by
  have hfst : fstHalf (d := 8) (vecAdd fieldF2 x y) = vecAdd fieldF2 (fstHalf (d := 8) x) (fstHalf (d := 8) y) := rfl
  have hsnd : sndHalf (d := 8) (vecAdd fieldF2 x y) = vecAdd fieldF2 (sndHalf (d := 8) x) (sndHalf (d := 8) y) := rfl
  simp only [sigma2, hfst, hsnd, sigma1F2_add, (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_add, joinHalf_vecAdd]

private lemma sigma2_smul (c : fieldF2.Carrier) (x : Fin (8 + 8) → fieldF2.Carrier) :
    sigma2 (vecSmul fieldF2 c x) = vecSmul fieldF2 c (sigma2 x) := by
  have hfst : fstHalf (d := 8) (vecSmul fieldF2 c x) = vecSmul fieldF2 c (fstHalf (d := 8) x) := rfl
  have hsnd : sndHalf (d := 8) (vecSmul fieldF2 c x) = vecSmul fieldF2 c (sndHalf (d := 8) x) := rfl
  simp only [sigma2, hfst, hsnd, sigma1F2_smul, (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_smul, joinHalf_vecSmul]

private lemma sigma2_invol (x : Fin (8 + 8) → fieldF2.Carrier) :
    sigma2 (sigma2 x) = x := by
  simp only [sigma2, fstHalf_joinHalf, sndHalf_joinHalf, sigma1F2_invol,
             sigma1F2_comm_theta1, (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_invol, joinHalf_eta]

private lemma sigma2_mul (x y : Fin (8 + 8) → fieldF2.Carrier) :
    sigma2 (algE2.mul x y) = algE2.mul (sigma2 y) (sigma2 x) := by
  show sigma2 (twistedMul fieldF1 (4 + 4) algE1 autoTheta1 x y) =
       twistedMul fieldF1 (4 + 4) algE1 autoTheta1 (sigma2 y) (sigma2 x)
  simp only [sigma2, twistedMul, fstHalf_joinHalf, sndHalf_joinHalf]
  congr 1
  · rw [sigma1F2_add, sigma1F2_smul, sigma1F2_mul, sigma1F2_mul,
        sigma1F2_comm_theta1, (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_invol]
  · rw [sigma1F2_add, sigma1F2_mul, sigma1F2_mul,
        (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_add,
        (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_mul,
        (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_mul,
        sigma1F2_comm_theta1, (extAuto fieldF1 (4 + 4) algE1 autoTheta1).f_invol,
        vecAdd_comm]

/-- The 6 symmetric standard basis indices `{0, 4, 8, 13, 14, 15}` of `σ2`. -/
private def symIdx2 (i : Fin 6) : Fin 16 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨8, by decide⟩
  | 3 => ⟨13, by decide⟩
  | 4 => ⟨14, by decide⟩
  | _ => ⟨15, by decide⟩

/-- The 10 skew-symmetric standard basis indices `{1, 2, 3, 5, 6, 7, 9, 10, 11, 12}` of `σ2`. -/
private def skewIdx2 (j : Fin 10) : Fin 16 :=
  match j.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨10, by decide⟩
  | 8 => ⟨11, by decide⟩
  | _ => ⟨12, by decide⟩

private lemma sigma2_coord (x : Fin 16 → fieldF2.Carrier) (k : Fin 16) :
    sigma2 x k =
      if k.val = 0 ∨ k.val = 4 ∨ k.val = 8 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15
      then x k else fieldF2.neg (x k) := by
  have h1 : sigma2 x k = joinHalf (d := 8) (sigma1F2 (fstHalf (d := 8) x))
      (joinHalf (d := 4) (fstHalf (d := 4) (sigma1F2 (sndHalf (d := 8) x)))
        (vecNeg fieldF2 (sndHalf (d := 4) (sigma1F2 (sndHalf (d := 8) x))))) k := by
    change joinHalf (d := 8) (sigma1F2 (fstHalf (d := 8) x))
      (extAutoFn fieldF1 autoTheta1 (sigma1F2 (sndHalf (d := 8) x))) k = _
    rw [extAutoFn_autoTheta1]
  rw [h1]
  rcases k with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 =>
    show fieldF2.neg (x ⟨12, by decide⟩) = _
    simp only [show ¬(12 : Nat) = 0 by decide, show ¬(12 : Nat) = 4 by decide,
               show ¬(12 : Nat) = 8 by decide, show ¬(12 : Nat) = 13 by decide,
               show ¬(12 : Nat) = 14 by decide, show ¬(12 : Nat) = 15 by decide,
               or_self, ↓reduceIte]
  | 13 =>
    show fieldF2.neg (fieldF2.neg (x ⟨13, by decide⟩)) = _
    simp only [k_neg_neg, or_true, true_or, ↓reduceIte]
  | 14 =>
    show fieldF2.neg (fieldF2.neg (x ⟨14, by decide⟩)) = _
    simp only [k_neg_neg, or_true, true_or, ↓reduceIte]
  | 15 =>
    show fieldF2.neg (fieldF2.neg (x ⟨15, by decide⟩)) = _
    simp only [k_neg_neg, or_true, ↓reduceIte]
  | _ + 16 => omega

private noncomputable def algE2SympInv : SympInv fieldF2 2 algE2 where
  sigma := sigma2
  sigma_add := sigma2_add
  sigma_smul := sigma2_smul
  sigma_mul := sigma2_mul
  sigma_invol := sigma2_invol
  symBasis := fun i => stdBasis fieldF2 (symIdx2 i)
  skewBasis := fun j => stdBasis fieldF2 (skewIdx2 j)
  symBasis_sym := fun i => by
    funext k; rw [sigma2_coord]
    by_cases hki : k = symIdx2 i
    · subst hki
      have hmem : (symIdx2 i).val = 0 ∨ (symIdx2 i).val = 4 ∨ (symIdx2 i).val = 8 ∨
                  (symIdx2 i).val = 13 ∨ (symIdx2 i).val = 14 ∨ (symIdx2 i).val = 15 := by
        revert i; decide
      simp only [hmem, ↓reduceIte]
    · simp only [stdBasis, hki, ↓reduceIte]
      split
      · rfl
      · exact k_neg_zero fieldF2
  skewBasis_skew := fun j => by
    funext k; rw [sigma2_coord]
    by_cases hkj : k = skewIdx2 j
    · subst hkj
      have hnot : ¬ ((skewIdx2 j).val = 0 ∨ (skewIdx2 j).val = 4 ∨ (skewIdx2 j).val = 8 ∨
                     (skewIdx2 j).val = 13 ∨ (skewIdx2 j).val = 14 ∨ (skewIdx2 j).val = 15) := by
        revert j; decide
      simp only [hnot, ↓reduceIte]; rfl
    · simp only [vecNeg, stdBasis, hkj, ↓reduceIte]
      split
      · exact (k_neg_zero fieldF2).symm
      · rfl
  sym_skew_indep := fun c e hce => by
    have hsym_inj : ∀ a b : Fin 6, symIdx2 a = symIdx2 b → a = b := by decide
    have hskew_inj : ∀ a b : Fin 10, skewIdx2 a = skewIdx2 b → a = b := by decide
    have hdisj : ∀ (a : Fin 6) (b : Fin 10), symIdx2 a ≠ skewIdx2 b := by decide
    constructor
    · intro i
      have hcoord := congrFun hce (symIdx2 i)
      simp only [vecAdd, linComb, vecZero] at hcoord
      have hL : kSum fieldF2 (fun a : Fin 6 => fieldF2.mul (c a) (stdBasis fieldF2 (symIdx2 a) (symIdx2 i))) = c i := by
        rw [kSum_single fieldF2 _ i]
        · simp only [stdBasis, ↓reduceIte, k_mul_one]
        · intro a ha
          have hne : symIdx2 i ≠ symIdx2 a := fun h => ha (hsym_inj i a h).symm
          simp only [stdBasis, hne, ↓reduceIte, k_mul_zero]
      have hR : kSum fieldF2 (fun b : Fin 10 => fieldF2.mul (e b) (stdBasis fieldF2 (skewIdx2 b) (symIdx2 i))) = fieldF2.zero := by
        rw [← kSum_zero fieldF2]; apply kSum_congr fieldF2; intro b
        have hne : symIdx2 i ≠ skewIdx2 b := hdisj i b
        simp only [stdBasis, hne, ↓reduceIte, k_mul_zero]
      rw [hL, hR, k_add_zero] at hcoord
      exact hcoord
    · intro j
      have hcoord := congrFun hce (skewIdx2 j)
      simp only [vecAdd, linComb, vecZero] at hcoord
      have hL : kSum fieldF2 (fun a : Fin 6 => fieldF2.mul (c a) (stdBasis fieldF2 (symIdx2 a) (skewIdx2 j))) = fieldF2.zero := by
        rw [← kSum_zero fieldF2]; apply kSum_congr fieldF2; intro a
        have hne : skewIdx2 j ≠ symIdx2 a := (hdisj a j).symm
        simp only [stdBasis, hne, ↓reduceIte, k_mul_zero]
      have hR : kSum fieldF2 (fun b : Fin 10 => fieldF2.mul (e b) (stdBasis fieldF2 (skewIdx2 b) (skewIdx2 j))) = e j := by
        rw [kSum_single fieldF2 _ j]
        · simp only [stdBasis, ↓reduceIte, k_mul_one]
        · intro b hb
          have hne : skewIdx2 j ≠ skewIdx2 b := fun h => hb (hskew_inj j b h).symm
          simp only [stdBasis, hne, ↓reduceIte, k_mul_zero]
      rw [hL, hR, fieldF2.zero_add] at hcoord
      exact hcoord

private lemma part2_proof : ∃ (F : FieldS), RealizesAnisoC F 2 (titsIndexC_aniso 2) :=
  ⟨fieldF2, rfl, algE2, algE2_central, algE2_div, ⟨algE2SympInv⟩⟩

/-! ## Section 6: Main theorem assembly -/

/-- Complete proof of the four-part main theorem for MathOverflow 454119. -/
theorem main_proof :
    (∀ (K : FieldS) (m : Nat) (A : FinDimAlg K ((2 * m) * (2 * m))),
      IsCentral K ((2 * m) * (2 * m)) A →
      IsDivision K ((2 * m) * (2 * m)) A →
      Nonempty (SympInv K m A) →
      HasSplitSquare K ((2 * m) * (2 * m)) A) ∧
    (∃ (F : FieldS), RealizesAnisoC F 2 (titsIndexC_aniso 2)) ∧
    (∀ (K : FieldS), SatisfiesABHN2 K → ∀ m : Nat, 2 ≤ m →
      ¬ RealizesAnisoC K m (titsIndexC_aniso m)) ∧
    RealizesAnisoC ratQ 1 (titsIndexC_aniso 1) :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩

end OMA.P_mo_454119

/-- Final solution binding to `OMA.S_mo_454119.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_454119.main :=
  OMA.P_mo_454119.main_proof
