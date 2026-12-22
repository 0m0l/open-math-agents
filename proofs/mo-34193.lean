import OMAStatements.S_mo_34193

/-!
# Proof of `mo-34193`

First-principles proof that for every group `T`-complex `K`, the Eilenberg–Mac Lane classifying
space `W̄(K)` is a reduced simplicial `T`-complex whose crossed-complex carrier `ρ_{n+1}(W̄(K))`
is canonically isomorphic to the normalized Moore complex `N_n(K)` via `x ↦ (x, *_{W̄})`,
intertwining boundaries, cycles, and boundaries in every degree.
-/

namespace OMA.S_mo_34193.Proof

open OMA.S_mo_34193

private theorem mul_left_cancel (K : SimplicialGroup) {n : Nat} {a b c : K.obj n}
    (h : K.mul a b = K.mul a c) : b = c := by
  have h1 : K.mul (K.inv a) (K.mul a b) = K.mul (K.inv a) (K.mul a c) := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, ← K.mul_assoc, K.inv_mul_cancel, K.one_mul, K.one_mul] at h1
  exact h1

private theorem mul_right_cancel (K : SimplicialGroup) {n : Nat} {a b c : K.obj n}
    (h : K.mul b a = K.mul c a) : b = c := by
  have h1 : K.mul (K.mul b a) (K.inv a) = K.mul (K.mul c a) (K.inv a) :=
    congrArg (fun z => K.mul z (K.inv a)) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel, K.mul_one, K.mul_one] at h1
  exact h1

private theorem eq_mul_inv_of_mul_eq (K : SimplicialGroup) {n : Nat} {a b c : K.obj n}
    (h : K.mul a b = c) : a = K.mul c (K.inv b) := by
  rw [← h, K.mul_assoc, K.mul_inv_cancel, K.mul_one]

private theorem eq_inv_mul_of_mul_eq (K : SimplicialGroup) {n : Nat} {a b c : K.obj n}
    (h : K.mul a b = c) : b = K.mul (K.inv a) c := by
  rw [← h, ← K.mul_assoc, K.inv_mul_cancel, K.one_mul]

private theorem face_inv (K : SimplicialGroup) {n : Nat} (i : Fin (n + 2)) (a : K.obj (n + 1)) :
    K.face i (K.inv a) = K.inv (K.face i a) := by
  apply mul_left_cancel K (a := K.face i a)
  rw [← K.face_mul, K.mul_inv_cancel, K.face_one, K.mul_inv_cancel]

private theorem wbarFace_base (K : SimplicialGroup) :
    ∀ {n : Nat} (i : Fin (n + 2)), wbarFace K i (wbarBase K (n + 1)) = wbarBase K n
  | 0, _ => rfl
  | _ + 1, ⟨0, _⟩ => rfl
  | m + 1, ⟨1, _⟩ => by
    show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ (K.one (m + 1))) (K.one m), wbarBase K m) =
      (K.one m, wbarBase K m)
    rw [K.face_one, K.mul_one]
  | m + 1, ⟨k + 2, hk⟩ => by
    show (K.face ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ (K.one (m + 1)),
      wbarFace K ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ (wbarBase K (m + 1))) =
      (K.one m, wbarBase K m)
    rw [K.face_one, wbarFace_base K ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩]

private theorem wbar_face_face (K : SimplicialGroup) :
    ∀ {n : Nat} (i j : Fin (n + 2)), i.val ≤ j.val →
      ∀ x : WBarObj K (n + 2),
        wbarFace K i (wbarFace K j.succ x) = wbarFace K j (wbarFace K i.castSucc x)
  | 0, _, _, _, _ => rfl
  | m + 1, ⟨0, _⟩, ⟨0, _⟩, _, (_, (_, _)) => rfl
  | m + 1, ⟨0, _⟩, ⟨_ + 1, _⟩, _, (_, _) => rfl
  | m + 1, ⟨1, _⟩, ⟨0, _⟩, hij, _ => absurd hij (Nat.not_succ_le_zero 0)
  | m + 1, ⟨1, _⟩, ⟨1, _⟩, _, (a, (b, (c, tail))) => by
    show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ (K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 1))⟩ a))
        (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ b) c), tail) =
      (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) b)) c,
        tail)
    have hff := K.face_face (n := m) ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⟨0, Nat.zero_lt_succ (m + 1)⟩
      (Nat.le_refl 0) a
    rw [K.face_mul, K.mul_assoc]
    exact congrArg (fun z => (K.mul z (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ b) c), tail)) hff
  | m + 1, ⟨1, _⟩, ⟨j + 2, hj⟩, _, (a, (b, tail)) => by
    show (K.mul
        (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ (K.face ⟨j + 2, Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩ a))
        (K.face ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ b),
        wbarFace K ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ tail) =
      (K.face ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩
        (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) b),
        wbarFace K ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ tail)
    have hff := K.face_face (n := m) ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩
      (Nat.zero_le _) a
    rw [K.face_mul]
    exact congrArg (fun z => (K.mul z (K.face ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ b),
      wbarFace K ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ tail)) hff
  | m + 1, ⟨i + 2, _⟩, ⟨0, _⟩, hij, _ => absurd hij (Nat.not_succ_le_zero (i + 1))
  | m + 1, ⟨i + 2, _⟩, ⟨1, _⟩, hij, _ => absurd (Nat.le_of_succ_le_succ hij) (Nat.not_succ_le_zero i)
  | m + 1, ⟨i + 2, hi⟩, ⟨j + 2, hj⟩, hij, (a, tail) => by
    have hij' : i + 1 ≤ j + 1 := Nat.le_of_succ_le_succ hij
    have hff := K.face_face (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ hij' a
    have htail := wbar_face_face K (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j + 1, Nat.lt_of_succ_lt_succ hj⟩ hij' tail
    exact Prod.ext hff htail

private theorem wbar_degen_degen (K : SimplicialGroup) :
    ∀ {n : Nat} (i j : Fin (n + 1)), i.val ≤ j.val →
      ∀ x : WBarObj K n,
        wbarDegen K i.castSucc (wbarDegen K j x) = wbarDegen K j.succ (wbarDegen K i x)
  | 0, ⟨0, _⟩, ⟨0, _⟩, _, _ => by
    show (K.one 1, (K.one 0, PUnit.unit)) =
      (K.degen ⟨0, Nat.zero_lt_succ 0⟩ (K.one 0), (K.one 0, PUnit.unit))
    rw [K.degen_one]
  | m + 1, ⟨0, _⟩, ⟨0, _⟩, _, x => by
    show (K.one (m + 2), (K.one (m + 1), x)) =
      (K.degen ⟨0, Nat.zero_lt_succ (m + 1)⟩ (K.one (m + 1)), (K.one (m + 1), x))
    rw [K.degen_one]
  | m + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, _, (a, tail) => by
    show (K.one (m + 2),
        (K.degen ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a,
          wbarDegen K ⟨j, Nat.lt_of_succ_lt_succ hj⟩ tail)) =
      (K.degen ⟨j + 1, hj⟩ (K.one (m + 1)),
        (K.degen ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a,
          wbarDegen K ⟨j, Nat.lt_of_succ_lt_succ hj⟩ tail))
    rw [K.degen_one]
  | m + 1, ⟨i + 1, _⟩, ⟨0, _⟩, hij, _ => absurd hij (Nat.not_succ_le_zero i)
  | m + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij, (a, tail) => by
    have hij' : i ≤ j := Nat.le_of_succ_le_succ hij
    have hdd := K.degen_degen (n := m) ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij' a
    have htail := wbar_degen_degen K (n := m) ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij' tail
    exact Prod.ext hdd htail

private theorem wbar_face_degen_lt (K : SimplicialGroup) :
    ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)), i.val ≤ j.val →
      ∀ x : WBarObj K (n + 1),
        wbarFace K i.castSucc (wbarDegen K j.succ x) = wbarDegen K j (wbarFace K i x)
  | 0, ⟨0, _⟩, ⟨0, _⟩, _, (_, _) => rfl
  | 0, ⟨1, _⟩, ⟨0, _⟩, hij, _ => absurd hij (Nat.not_succ_le_zero 0)
  | m + 1, ⟨0, _⟩, ⟨0, _⟩, _, (_, _) => rfl
  | m + 1, ⟨0, _⟩, ⟨_ + 1, _⟩, _, (_, _) => rfl
  | m + 1, ⟨1, _⟩, ⟨0, _⟩, hij, _ => absurd hij (Nat.not_succ_le_zero 0)
  | m + 1, ⟨1, _⟩, ⟨j + 1, hj⟩, _, (a, (b, tail)) => by
    show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ (K.degen ⟨j + 1, hj⟩ a))
        (K.degen ⟨j, Nat.lt_of_succ_lt_succ hj⟩ b),
        wbarDegen K ⟨j, Nat.lt_of_succ_lt_succ hj⟩ tail) =
      (K.degen ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ a) b),
        wbarDegen K ⟨j, Nat.lt_of_succ_lt_succ hj⟩ tail)
    have hfd := K.face_degen_lt (n := m) ⟨0, Nat.zero_lt_succ (m + 1)⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.zero_le _) a
    rw [K.degen_mul]
    exact congrArg (fun z => (K.mul z (K.degen ⟨j, Nat.lt_of_succ_lt_succ hj⟩ b),
      wbarDegen K ⟨j, Nat.lt_of_succ_lt_succ hj⟩ tail)) hfd
  | m + 1, ⟨i + 2, _⟩, ⟨0, _⟩, hij, _ => absurd hij (Nat.not_succ_le_zero (i + 1))
  | m + 1, ⟨i + 2, hi⟩, ⟨j + 1, hj⟩, hij, (a, tail) => by
    have hij' : i + 1 ≤ j := Nat.le_of_succ_le_succ hij
    have hfd := K.face_degen_lt (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij' a
    have htail := wbar_face_degen_lt K (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij' tail
    exact Prod.ext hfd htail

private theorem wbar_face_degen_eq_left (K : SimplicialGroup) :
    ∀ {n : Nat} (i : Fin (n + 1)) (x : WBarObj K n),
      wbarFace K i.castSucc (wbarDegen K i x) = x
  | 0, _, PUnit.unit => rfl
  | m + 1, ⟨0, _⟩, _ => rfl
  | 1, ⟨1, _⟩, (a, PUnit.unit) => by
    show (K.mul (K.face ⟨0, Nat.zero_lt_succ 1⟩ (K.degen ⟨0, Nat.zero_lt_succ 0⟩ a)) (K.one 0),
        PUnit.unit) = (a, PUnit.unit)
    rw [K.mul_one]
    exact congrArg (fun z => (z, PUnit.unit)) (K.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ a)
  | m + 2, ⟨1, _⟩, (a, tail) => by
    show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ (K.degen ⟨0, Nat.zero_lt_succ (m + 1)⟩ a))
        (K.one (m + 1)), tail) = (a, tail)
    rw [K.mul_one]
    exact congrArg (fun z => (z, tail)) (K.face_degen_eq_left ⟨0, Nat.zero_lt_succ (m + 1)⟩ a)
  | m + 1, ⟨i + 2, hi⟩, (a, tail) => by
    have h1 := K.face_degen_eq_left (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩ a
    have h2 := wbar_face_degen_eq_left K (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩ tail
    exact Prod.ext h1 h2

private theorem wbar_face_degen_eq_right (K : SimplicialGroup) :
    ∀ {n : Nat} (i : Fin (n + 1)) (x : WBarObj K n),
      wbarFace K i.succ (wbarDegen K i x) = x
  | 0, _, PUnit.unit => rfl
  | m + 1, ⟨0, _⟩, (a, tail) => by
    show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ (K.one (m + 1))) a, tail) = (a, tail)
    rw [K.face_one, K.one_mul]
  | m + 1, ⟨i + 1, hi⟩, (a, tail) => by
    have h1 := K.face_degen_eq_right (n := m) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a
    have h2 := wbar_face_degen_eq_right K (n := m) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ tail
    exact Prod.ext h1 h2

private theorem wbar_face_degen_gt (K : SimplicialGroup) :
    ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)), j.val < i.val →
      ∀ x : WBarObj K (n + 1),
        wbarFace K i.succ (wbarDegen K j.castSucc x) = wbarDegen K j (wbarFace K i x)
  | 0, ⟨0, _⟩, ⟨0, _⟩, hji, _ => absurd hji (Nat.lt_irrefl 0)
  | 0, ⟨1, _⟩, ⟨0, _⟩, _, (_, _) => by
    show (K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (K.one 1), PUnit.unit) =
      (K.one 0, PUnit.unit)
    rw [K.face_one]
  | m + 1, ⟨0, _⟩, _, hji, _ => absurd hji (Nat.not_lt_zero _)
  | m + 1, ⟨1, _⟩, ⟨0, _⟩, _, (a, (b, tail)) => by
    show (K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 1))⟩ (K.one (m + 2)),
        (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ a) b, tail)) =
      (K.one (m + 1), (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ a) b, tail))
    rw [K.face_one]
  | m + 1, ⟨1, _⟩, ⟨j + 1, _⟩, hji, _ => absurd (Nat.lt_of_succ_lt_succ hji) (Nat.not_lt_zero j)
  | m + 1, ⟨i + 2, hi⟩, ⟨0, _⟩, _, (a, tail) => by
    show (K.face ⟨i + 2, hi⟩ (K.one (m + 2)),
        (K.face ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩ a,
          wbarFace K ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩ tail)) =
      (K.one (m + 1),
        (K.face ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩ a,
          wbarFace K ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩ tail))
    rw [K.face_one]
  | m + 1, ⟨i + 2, hi⟩, ⟨j + 1, hj⟩, hji, (a, tail) => by
    have hji' : j < i + 1 := Nat.lt_of_succ_lt_succ hji
    have hfd := K.face_degen_gt (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hji' a
    have htail := wbar_face_degen_gt K (n := m) ⟨i + 1, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hji' tail
    exact Prod.ext hfd htail

private theorem wbar_degen_thin (K : GroupTComplex) :
    ∀ {n : Nat} (i : Fin (n + 1)) (x : WBarObj K.toSimplicialGroup n),
      WBarThin K n (wbarDegen K.toSimplicialGroup i x)
  | 0, _, _ => rfl
  | m + 1, ⟨0, _⟩, _ => K.thin_one m
  | _ + 1, ⟨j + 1, hj⟩, (a, _) => K.tcomplex.degen_thin ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a

private theorem wbarFace_zero (K : SimplicialGroup) :
    ∀ {n : Nat} (a : K.obj n) (b : WBarObj K n),
      wbarFace K ⟨0, Nat.zero_lt_succ (n + 1)⟩ (a, b) = b
  | 0, _, PUnit.unit => rfl
  | _ + 1, _, _ => rfl

private theorem wbarFace_ge_two_fst (K : SimplicialGroup) {m : Nat}
    (p : Nat) (hp : p + 2 < m + 3) (x : WBarObj K (m + 2)) :
    (wbarFace K ⟨p + 2, hp⟩ x).1 =
      K.face ⟨p + 1, Nat.lt_of_succ_lt_succ hp⟩ x.1 := by
  cases x with
  | mk a tail => rfl

private theorem wbar_horn_filler_zero (K : GroupTComplex) (m : Nat)
    (fs : ∀ i : Fin (m + 3), i ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩ → WBarObj K.toSimplicialGroup (m + 1))
    (hcompat : WBarHornCompat K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (m + 2)⟩ fs) :
    ∃ x : WBarObj K.toSimplicialGroup (m + 2),
      (WBarThin K (m + 1) x ∧
        ∀ (i : Fin (m + 3)) (hi : i ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩),
          wbarFace K.toSimplicialGroup i x = fs i hi) ∧
      ∀ y : WBarObj K.toSimplicialGroup (m + 2),
        WBarThin K (m + 1) y →
        (∀ (i : Fin (m + 3)) (hi : i ≠ ⟨0, Nat.zero_lt_succ (m + 2)⟩),
          wbarFace K.toSimplicialGroup i y = fs i hi) →
        y = x := by
  let gs : ∀ i : Fin (m + 2), i ≠ ⟨0, Nat.zero_lt_succ (m + 1)⟩ → K.obj m :=
    fun i _ => (fs i.succ (Fin.succ_ne_zero i)).1
  have hgs : HornCompat K.toSimplicialSet ⟨0, Nat.zero_lt_succ (m + 1)⟩ gs := by
    cases m with
    | zero => trivial
    | succ r =>
      intro i j hij hi _
      cases i with
      | mk iv hil =>
        cases iv with
        | zero => exact absurd rfl hi
        | succ iv' =>
          have h1 := hcompat ⟨iv' + 2, Nat.succ_lt_succ hil⟩ j.succ
            (Nat.succ_le_succ hij)
            (by intro h; cases h) (Fin.succ_ne_zero _)
          have h1_fst := congrArg Prod.fst h1
          have hL : (wbarFace K.toSimplicialGroup ⟨iv' + 2, Nat.succ_lt_succ hil⟩
              (fs j.succ.succ (Fin.succ_ne_zero j.succ))).1 =
            K.face ⟨iv' + 1, hil⟩ (fs j.succ.succ (Fin.succ_ne_zero j.succ)).1 :=
            wbarFace_ge_two_fst K.toSimplicialGroup iv' (Nat.succ_lt_succ hil) _
          have hR : (wbarFace K.toSimplicialGroup j.succ
              (fs ⟨iv' + 2, Nat.succ_lt_succ (Nat.lt_succ_of_lt hil)⟩
                (by intro h; cases h))).1 =
            K.face j (fs ⟨iv' + 2, Nat.succ_lt_succ (Nat.lt_succ_of_lt hil)⟩
              (by intro h; cases h)).1 := by
            cases j with
            | mk jv hjl =>
              cases jv with
              | zero => exact absurd hij (Nat.not_succ_le_zero iv')
              | succ jv' =>
                exact wbarFace_ge_two_fst K.toSimplicialGroup jv' (Nat.succ_lt_succ hjl) _
          exact hL.symm.trans (h1_fst.trans hR)
  obtain ⟨x, ⟨hx_thin, hx_faces⟩, hx_uniq⟩ :=
    K.tcomplex.horn_filler ⟨0, Nat.zero_lt_succ (m + 1)⟩ gs hgs
  have h1ne : (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 1))⟩ : Fin (m + 3)) ≠
      ⟨0, Nat.zero_lt_succ (m + 2)⟩ := by
    intro h; cases h
  let f1 := fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 1))⟩ h1ne
  let tail : WBarObj K.toSimplicialGroup (m + 1) :=
    (K.mul (K.inv (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x)) f1.1, f1.2)
  refine ⟨(x, tail), ⟨hx_thin, ?_⟩, ?_⟩
  · intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero =>
          show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x)
            (K.mul (K.inv (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x)) f1.1), f1.2) =
            fs ⟨1, hil⟩ hi
          rw [← K.mul_assoc, K.mul_inv_cancel, K.one_mul]
          rfl
        | succ j =>
          have hfst : K.face ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ x =
              (fs ⟨j + 2, hil⟩ hi).1 :=
            hx_faces ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ (by intro h; cases h)
          have hsnd : wbarFace K.toSimplicialGroup ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ tail =
              (fs ⟨j + 2, hil⟩ hi).2 := by
            cases m with
            | zero =>
              cases (fs ⟨j + 2, hil⟩ hi).2
              rfl
            | succ r =>
              cases j with
              | zero =>
                have hc := hcompat ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                  (Nat.le_refl 1) h1ne (Fin.succ_ne_zero _)
                cases hf1 : f1 with
                | mk f1a f1t =>
                  cases f1t with
                  | mk b1 u1 =>
                    cases hf2 : fs ⟨2, hil⟩ hi with
                    | mk f2a f2t =>
                      cases f2t with
                      | mk f2b f2u =>
                        change wbarFace K.toSimplicialGroup
                            ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ (fs ⟨2, hil⟩ hi) =
                          wbarFace K.toSimplicialGroup
                            ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ f1 at hc
                        rw [hf1, hf2] at hc
                        change (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ f2a) f2b, f2u) =
                          (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ f1a) b1, u1) at hc
                        have hc1 := congrArg Prod.fst hc
                        have hc2 := congrArg Prod.snd hc
                        dsimp only at hc1 hc2
                        have hfa : K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ x = f2a := by
                          simpa [hf2] using hfst
                        have hff : K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                            (K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ x) =
                            K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                              (K.face ⟨0, Nat.zero_lt_succ (r + 2)⟩ x) :=
                          K.face_face (n := r) ⟨0, Nat.zero_lt_succ (r + 1)⟩
                            ⟨0, Nat.zero_lt_succ (r + 1)⟩ (Nat.le_refl 0) x
                        show (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                            (K.mul (K.inv (K.face ⟨0, Nat.zero_lt_succ (r + 2)⟩ x)) f1.1))
                            f1.2.1, f1.2.2) = (f2b, f2u)
                        rw [hf1]
                        dsimp only
                        rw [K.face_mul, face_inv, K.mul_assoc, ← hc1, ← hfa, hff,
                          ← K.mul_assoc, K.inv_mul_cancel, K.one_mul, ← hc2]
              | succ p =>
                have hc := hcompat ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                  ⟨p + 2, Nat.lt_of_succ_lt_succ hil⟩
                  (Nat.succ_le_succ (Nat.zero_le (p + 1))) h1ne (by intro h; cases h)
                cases hf1 : f1 with
                | mk f1a f1t =>
                  cases hf3 : fs ⟨p + 3, hil⟩ hi with
                  | mk f3a f3t =>
                    cases f3t with
                    | mk f3b f3u =>
                      change wbarFace K.toSimplicialGroup
                          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ (fs ⟨p + 3, hil⟩ hi) =
                        wbarFace K.toSimplicialGroup
                          ⟨p + 2, Nat.lt_of_succ_lt_succ hil⟩ f1 at hc
                      rw [hf1, hf3] at hc
                      change (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ f3a) f3b, f3u) =
                        (K.face ⟨p + 1, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hil)⟩ f1a,
                          wbarFace K.toSimplicialGroup
                            ⟨p + 1, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hil)⟩ f1t) at hc
                      have hc1 := congrArg Prod.fst hc
                      have hc2 := congrArg Prod.snd hc
                      dsimp only at hc1 hc2
                      have hfa : K.face ⟨p + 2, Nat.lt_of_succ_lt_succ hil⟩ x = f3a := by
                        simpa [hf3] using hfst
                      have hff : K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                          (K.face ⟨p + 2, Nat.lt_of_succ_lt_succ hil⟩ x) =
                          K.face ⟨p + 1, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hil)⟩
                            (K.face ⟨0, Nat.zero_lt_succ (r + 2)⟩ x) :=
                        K.face_face (n := r) ⟨0, Nat.zero_lt_succ (r + 1)⟩
                          ⟨p + 1, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hil)⟩
                          (Nat.zero_le _) x
                      show (K.face ⟨p + 1, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hil)⟩
                          (K.mul (K.inv (K.face ⟨0, Nat.zero_lt_succ (r + 2)⟩ x)) f1.1),
                          wbarFace K.toSimplicialGroup
                            ⟨p + 1, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hil)⟩ f1.2) =
                        (f3b, f3u)
                      rw [hf1]
                      dsimp only
                      rw [K.face_mul, face_inv, ← hc1, ← hfa, hff,
                        ← K.mul_assoc, K.inv_mul_cancel, K.one_mul, ← hc2]
          exact Prod.ext hfst hsnd
  · intro y hy_thin hy_faces
    cases y with
    | mk x' tail' =>
      cases tail' with
      | mk t1' t2' =>
        have hx' : x' = x := by
          apply hx_uniq x' hy_thin
          intro i hi
          have hf := congrArg Prod.fst (hy_faces i.succ (Fin.succ_ne_zero i))
          cases i with
          | mk iv hil =>
            cases iv with
            | zero => exact absurd rfl hi
            | succ iv' =>
              exact hf
        subst hx'
        have hf1 := hy_faces ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 1))⟩ h1ne
        have hf1_fst := congrArg Prod.fst hf1
        have hf1_snd := congrArg Prod.snd hf1
        dsimp [wbarFace] at hf1_fst hf1_snd
        have ht1 : t1' = K.mul (K.inv (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x')) f1.1 :=
          eq_inv_mul_of_mul_eq K.toSimplicialGroup hf1_fst
        exact Prod.ext rfl (Prod.ext ht1 hf1_snd)

private theorem wbar_horn_filler_succ (K : GroupTComplex) (m : Nat) (k0 : Fin (m + 2))
    (fs : ∀ i : Fin (m + 3), i ≠ k0.succ → WBarObj K.toSimplicialGroup (m + 1))
    (hcompat : WBarHornCompat K.toSimplicialGroup k0.succ fs) :
    ∃ x : WBarObj K.toSimplicialGroup (m + 2),
      (WBarThin K (m + 1) x ∧
        ∀ (i : Fin (m + 3)) (hi : i ≠ k0.succ),
          wbarFace K.toSimplicialGroup i x = fs i hi) ∧
      ∀ y : WBarObj K.toSimplicialGroup (m + 2),
        WBarThin K (m + 1) y →
        (∀ (i : Fin (m + 3)) (hi : i ≠ k0.succ),
          wbarFace K.toSimplicialGroup i y = fs i hi) →
        y = x := by
  have h0ne : (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) ≠ k0.succ :=
    (Fin.succ_ne_zero k0).symm
  let tail : WBarObj K.toSimplicialGroup (m + 1) := fs ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne
  let gs : ∀ i : Fin (m + 2), i ≠ k0 → K.obj m := fun i hi =>
    match i with
    | ⟨0, _⟩ =>
      K.mul (fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 1))⟩
        (fun h => hi (Fin.succ_inj.mp h))).1 (K.inv tail.1)
    | ⟨j + 1, hj⟩ =>
      (fs ⟨j + 2, Nat.succ_lt_succ hj⟩ (fun h => hi (Fin.succ_inj.mp h))).1
  have hgs : HornCompat K.toSimplicialSet k0 gs := by
    cases m with
    | zero => trivial
    | succ r =>
      intro i j hij hi hj
      cases i with
      | mk iv hil =>
        cases iv with
        | zero =>
          have h1ne : (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ : Fin (r + 4)) ≠
              k0.succ := fun h => hi (Fin.succ_inj.mp h)
          have hjne : j.succ.succ ≠ k0.succ := fun h => hj (Fin.succ_inj.mp h)
          cases j with
          | mk jv hjl =>
            cases jv with
            | zero =>
              have hc00 := hcompat ⟨0, Nat.zero_lt_succ (r + 2)⟩ ⟨0, Nat.zero_lt_succ (r + 2)⟩
                (Nat.le_refl 0) h0ne h1ne
              have hc01 := hcompat ⟨0, Nat.zero_lt_succ (r + 2)⟩
                ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ (Nat.zero_le 1) h0ne hjne
              have hc11 := hcompat ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ (Nat.le_refl 1) h1ne hjne
              cases htail_eq : tail with
              | mk t0 t_rest =>
                cases t_rest with
                | mk t1 tr =>
                  cases hf1 : fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne with
                  | mk f1a f1t =>
                    cases hf2 : fs ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1)))⟩
                        hjne with
                    | mk f2a f2t =>
                      have hc00' : f1t = (t1, tr) := by
                        change wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (r + 2)⟩
                            (fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne) =
                          wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (r + 2)⟩ tail at hc00
                        rw [hf1, htail_eq] at hc00
                        exact hc00
                      have hc01' : f2t = (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ t0) t1, tr) := by
                        change wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (r + 2)⟩
                            (fs ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1)))⟩ hjne) =
                          wbarFace K.toSimplicialGroup
                            ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩ tail at hc01
                        rw [hf2, htail_eq] at hc01
                        exact hc01
                      have hc11' :
                          wbarFace K.toSimplicialGroup ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                            (f2a, f2t) =
                          wbarFace K.toSimplicialGroup ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                            (f1a, f1t) := by
                        change wbarFace K.toSimplicialGroup ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                            (fs ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1)))⟩ hjne) =
                          wbarFace K.toSimplicialGroup ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                            (fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne) at hc11
                        rw [hf1, hf2] at hc11
                        exact hc11
                      rw [hc00', hc01'] at hc11'
                      change (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ f2a)
                          (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ t0) t1), tr) =
                        (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ f1a) t1, tr) at hc11'
                      have hc11_fst := congrArg Prod.fst hc11'
                      rw [← K.mul_assoc] at hc11_fst
                      have hcancel := mul_right_cancel K.toSimplicialGroup hc11_fst
                      have hres := eq_mul_inv_of_mul_eq K.toSimplicialGroup hcancel
                      show K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                          (fs ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1)))⟩ hjne).1 =
                        K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                          (K.mul (fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne).1
                            (K.inv tail.1))
                      rw [hf2, hf1, htail_eq]
                      dsimp only
                      rw [K.face_mul, face_inv]
                      exact hres
            | succ p =>
              have hc0p := hcompat ⟨0, Nat.zero_lt_succ (r + 2)⟩
                ⟨p + 2, Nat.succ_lt_succ hjl⟩ (Nat.zero_le _) h0ne hjne
              have hc1p := hcompat ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                ⟨p + 2, Nat.succ_lt_succ hjl⟩ (Nat.succ_le_succ (Nat.zero_le (p + 1))) h1ne hjne
              cases htail_eq : tail with
              | mk t0 t_rest =>
                cases hf1 : fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne with
                | mk f1a f1t =>
                  cases hf3 : fs ⟨p + 3, Nat.succ_lt_succ (Nat.succ_lt_succ hjl)⟩ hjne with
                  | mk f3a f3t =>
                    have hc0p' : f3t = (K.face ⟨p + 1, hjl⟩ t0,
                        wbarFace K.toSimplicialGroup ⟨p + 1, hjl⟩ t_rest) := by
                      change wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (r + 2)⟩
                          (fs ⟨p + 3, Nat.succ_lt_succ (Nat.succ_lt_succ hjl)⟩ hjne) =
                        wbarFace K.toSimplicialGroup ⟨p + 2, Nat.succ_lt_succ hjl⟩ tail at hc0p
                      rw [hf3, htail_eq] at hc0p
                      exact hc0p
                    have hc1p' :
                        wbarFace K.toSimplicialGroup ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                          (f3a, f3t) =
                        wbarFace K.toSimplicialGroup ⟨p + 2, Nat.succ_lt_succ hjl⟩
                          (f1a, f1t) := by
                      change wbarFace K.toSimplicialGroup ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
                          (fs ⟨p + 3, Nat.succ_lt_succ (Nat.succ_lt_succ hjl)⟩ hjne) =
                        wbarFace K.toSimplicialGroup ⟨p + 2, Nat.succ_lt_succ hjl⟩
                          (fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne) at hc1p
                      rw [hf3, hf1] at hc1p
                      exact hc1p
                    rw [hc0p'] at hc1p'
                    change (K.mul (K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩ f3a)
                        (K.face ⟨p + 1, hjl⟩ t0),
                        wbarFace K.toSimplicialGroup ⟨p + 1, hjl⟩ t_rest) =
                      (K.face ⟨p + 1, hjl⟩ f1a,
                        wbarFace K.toSimplicialGroup ⟨p + 1, hjl⟩ f1t) at hc1p'
                    have hc1p_fst := congrArg Prod.fst hc1p'
                    have hres := eq_mul_inv_of_mul_eq K.toSimplicialGroup hc1p_fst
                    show K.face ⟨0, Nat.zero_lt_succ (r + 1)⟩
                        (fs ⟨p + 3, Nat.succ_lt_succ (Nat.succ_lt_succ hjl)⟩ hjne).1 =
                      K.face ⟨p + 1, hjl⟩
                        (K.mul (fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 2))⟩ h1ne).1
                          (K.inv tail.1))
                    rw [hf3, hf1, htail_eq]
                    dsimp only
                    rw [K.face_mul, face_inv]
                    exact hres
        | succ q =>
          have hine : (⟨q + 2, Nat.succ_lt_succ (Nat.lt_succ_of_lt hil)⟩ : Fin (r + 4)) ≠
              k0.succ := fun h => hi (Fin.succ_inj.mp h)
          have hjne : j.succ.succ ≠ k0.succ := fun h => hj (Fin.succ_inj.mp h)
          have hcip := hcompat ⟨q + 2, Nat.succ_lt_succ hil⟩ j.succ
            (Nat.succ_le_succ hij) hine hjne
          have hcip_fst := congrArg Prod.fst hcip
          have hL := wbarFace_ge_two_fst K.toSimplicialGroup q (Nat.succ_lt_succ hil)
            (fs j.succ.succ hjne)
          have hR : (wbarFace K.toSimplicialGroup j.succ
              (fs ⟨q + 2, Nat.succ_lt_succ (Nat.lt_succ_of_lt hil)⟩ hine)).1 =
            K.face j (fs ⟨q + 2, Nat.succ_lt_succ (Nat.lt_succ_of_lt hil)⟩ hine).1 := by
            cases j with
            | mk jv hjl =>
              cases jv with
              | zero => exact absurd hij (Nat.not_succ_le_zero q)
              | succ jv' =>
                exact wbarFace_ge_two_fst K.toSimplicialGroup jv' (Nat.succ_lt_succ hjl) _
          exact hL.symm.trans (hcip_fst.trans hR)
  obtain ⟨x, ⟨hx_thin, hx_faces⟩, hx_uniq⟩ := K.tcomplex.horn_filler k0 gs hgs
  refine ⟨(x, tail), ⟨hx_thin, ?_⟩, ?_⟩
  · intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => rfl
      | succ iv' =>
        have hi0 : (⟨iv', Nat.lt_of_succ_lt_succ hil⟩ : Fin (m + 2)) ≠ k0 :=
          fun h => hi (congrArg Fin.succ h)
        cases iv' with
        | zero =>
          have hdx := hx_faces ⟨0, Nat.zero_lt_succ (m + 1)⟩ hi0
          have hc00 := hcompat ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⟨0, Nat.zero_lt_succ (m + 1)⟩
            (Nat.le_refl 0) h0ne hi
          cases htail_eq : tail with
          | mk t0 t_rest =>
            cases hf1 : fs ⟨1, hil⟩ hi with
            | mk f1a f1t =>
              have hc00' : f1t = t_rest := by
                change wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (m + 1)⟩ (fs ⟨1, hil⟩ hi) =
                  wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (m + 1)⟩ tail at hc00
                rw [hf1, htail_eq, wbarFace_zero, wbarFace_zero] at hc00
                exact hc00
              show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x) t0, t_rest) = (f1a, f1t)
              have hdx' : K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x = K.mul f1a (K.inv t0) := by
                change K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x =
                  K.mul (fs ⟨1, hil⟩ hi).1 (K.inv tail.1) at hdx
                rw [hf1, htail_eq] at hdx
                exact hdx
              rw [hdx', K.mul_assoc, K.inv_mul_cancel, K.mul_one, hc00']
        | succ j =>
          have hdx := hx_faces ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ hi0
          have hc0j := hcompat ⟨0, Nat.zero_lt_succ (m + 1)⟩
            ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ (Nat.zero_le _) h0ne hi
          have hfst : K.face ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ x = (fs ⟨j + 2, hil⟩ hi).1 :=
            hdx
          have hsnd : wbarFace K.toSimplicialGroup ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ tail =
              (fs ⟨j + 2, hil⟩ hi).2 := by
            change wbarFace K.toSimplicialGroup ⟨0, Nat.zero_lt_succ (m + 1)⟩ (fs ⟨j + 2, hil⟩ hi) =
              wbarFace K.toSimplicialGroup ⟨j + 1, Nat.lt_of_succ_lt_succ hil⟩ tail at hc0j
            cases hfj : fs ⟨j + 2, hil⟩ hi with
            | mk fa ft =>
              rw [hfj, wbarFace_zero] at hc0j
              exact hc0j.symm
          exact Prod.ext hfst hsnd
  · intro y hy_thin hy_faces
    cases y with
    | mk x' tail' =>
      have htail' : tail' = tail := hy_faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ h0ne
      subst htail'
      have hx' : x' = x := by
        apply hx_uniq x' hy_thin
        intro i hi
        have his : i.succ ≠ k0.succ := fun h => hi (Fin.succ_inj.mp h)
        cases i with
        | mk iv hil =>
          cases iv with
          | zero =>
            have hf1 := congrArg Prod.fst (hy_faces ⟨1, Nat.succ_lt_succ hil⟩ his)
            cases htail_eq : tail with
            | mk t0 t_rest =>
              rw [htail_eq] at hf1
              dsimp [wbarFace] at hf1
              have hres := eq_mul_inv_of_mul_eq K.toSimplicialGroup hf1
              change K.face ⟨0, hil⟩ x' = K.mul (fs ⟨1, Nat.succ_lt_succ hil⟩ his).1 (K.inv tail.1)
              rw [htail_eq]
              exact hres
          | succ j =>
            exact congrArg Prod.fst (hy_faces ⟨j + 2, Nat.succ_lt_succ hil⟩ his)
      exact Prod.ext hx' rfl

private theorem wbar_horn_filler (K : GroupTComplex) :
    ∀ {n : Nat} (k : Fin (n + 2))
      (fs : ∀ i : Fin (n + 2), i ≠ k → WBarObj K.toSimplicialGroup n),
      WBarHornCompat K.toSimplicialGroup k fs →
      ∃ x : WBarObj K.toSimplicialGroup (n + 1),
        (WBarThin K n x ∧
          ∀ (i : Fin (n + 2)) (hi : i ≠ k), wbarFace K.toSimplicialGroup i x = fs i hi) ∧
        ∀ y : WBarObj K.toSimplicialGroup (n + 1),
          WBarThin K n y →
          (∀ (i : Fin (n + 2)) (hi : i ≠ k), wbarFace K.toSimplicialGroup i y = fs i hi) →
          y = x
  | 0, _, fs, _ => by
    refine ⟨(K.one 0, PUnit.unit), ⟨rfl, ?_⟩, ?_⟩
    · intro i hi
      cases fs i hi
      rfl
    · intro y hy _
      cases y with
      | mk a u =>
        cases u
        exact Prod.ext hy rfl
  | m + 1, ⟨0, _⟩, fs, hcompat => wbar_horn_filler_zero K m fs hcompat
  | m + 1, ⟨k + 1, hk⟩, fs, hcompat =>
    wbar_horn_filler_succ K m ⟨k, Nat.lt_of_succ_lt_succ hk⟩ fs hcompat

private theorem thin_zero_face_eq (K : GroupTComplex) (a : K.obj 1)
    (ha : K.tcomplex.thin 0 a) :
    K.face ⟨0, Nat.zero_lt_succ 1⟩ a = K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ a := by
  let fs : ∀ i : Fin 2, i ≠ ⟨0, Nat.zero_lt_succ 1⟩ → K.obj 0 :=
    fun _ _ => K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ a
  obtain ⟨u, _, hu_uniq⟩ :=
    K.tcomplex.horn_filler ⟨0, Nat.zero_lt_succ 1⟩ fs trivial
  have h1 : a = u := by
    apply hu_uniq a ha
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero => rfl
        | succ _ => omega
  have h2 : K.degen ⟨0, Nat.zero_lt_succ 0⟩
      (K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ a) = u := by
    apply hu_uniq _ (K.tcomplex.degen_thin ⟨0, Nat.zero_lt_succ 0⟩ _)
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero => exact K.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _
        | succ _ => omega
  have ha_eq : a = K.degen ⟨0, Nat.zero_lt_succ 0⟩
      (K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ a) := h1.trans h2.symm
  conv => lhs; rw [ha_eq]
  exact K.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _

private theorem wbar_thin_faces (K : GroupTComplex) :
    ∀ {n : Nat} (x : WBarObj K.toSimplicialGroup (n + 2)) (k : Fin (n + 3)),
      WBarThin K (n + 1) x →
      (∀ (i : Fin (n + 3)), i ≠ k → WBarThin K n (wbarFace K.toSimplicialGroup i x)) →
      WBarThin K n (wbarFace K.toSimplicialGroup k x)
  | 0, (a, (b, PUnit.unit)), ⟨0, _⟩, hx, hfaces => by
    have h1 : K.mul (K.face ⟨0, Nat.zero_lt_succ 1⟩ a) b = K.one 0 :=
      hfaces ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (by intro h; cases h)
    have h2 : K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ a = K.one 0 :=
      hfaces ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (by intro h; cases h)
    have h01 := thin_zero_face_eq K a hx
    rw [h01, h2, K.one_mul] at h1
    exact h1
  | 0, (a, (b, PUnit.unit)), ⟨1, _⟩, hx, hfaces => by
    have h0 : b = K.one 0 := hfaces ⟨0, Nat.zero_lt_succ 2⟩ (by intro h; cases h)
    have h2 : K.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ a = K.one 0 :=
      hfaces ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (by intro h; cases h)
    have h01 := thin_zero_face_eq K a hx
    show K.mul (K.face ⟨0, Nat.zero_lt_succ 1⟩ a) b = K.one 0
    rw [h01, h2, h0, K.one_mul]
  | 0, (a, (b, PUnit.unit)), ⟨2, _⟩, hx, hfaces => by
    have h0 : b = K.one 0 := hfaces ⟨0, Nat.zero_lt_succ 2⟩ (by intro h; cases h)
    have h1 : K.mul (K.face ⟨0, Nat.zero_lt_succ 1⟩ a) b = K.one 0 :=
      hfaces ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (by intro h; cases h)
    have h01 := thin_zero_face_eq K a hx
    rw [h0, K.mul_one, h01] at h1
    exact h1
  | m + 1, (a, (b, _)), ⟨0, _⟩, hx, hfaces => by
    have hd0 : K.tcomplex.thin m (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) := by
      apply K.tcomplex.thin_faces a ⟨0, Nat.zero_lt_succ (m + 2)⟩ hx
      intro i hi
      cases i with
      | mk iv hil =>
        cases iv with
        | zero => exact absurd rfl hi
        | succ j =>
          exact hfaces ⟨j + 2, Nat.succ_lt_succ hil⟩ (by intro h; cases h)
    have h1 : K.tcomplex.thin m (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) b) :=
      hfaces ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 2))⟩ (by intro h; cases h)
    have hb : b = K.mul (K.inv (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a))
        (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) b) := by
      rw [← K.mul_assoc, K.inv_mul_cancel, K.one_mul]
    show K.tcomplex.thin m b
    rw [hb]
    exact K.thin_mul (K.thin_inv hd0) h1
  | m + 1, (a, (b, _)), ⟨1, _⟩, hx, hfaces => by
    have hd0 : K.tcomplex.thin m (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) := by
      apply K.tcomplex.thin_faces a ⟨0, Nat.zero_lt_succ (m + 2)⟩ hx
      intro i hi
      cases i with
      | mk iv hil =>
        cases iv with
        | zero => exact absurd rfl hi
        | succ j =>
          have hne : (⟨j + 2, Nat.succ_lt_succ hil⟩ : Fin (m + 4)) ≠
              ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 2))⟩ := by
            intro h; cases h
          exact hfaces ⟨j + 2, Nat.succ_lt_succ hil⟩ hne
    have h0 : K.tcomplex.thin m b :=
      hfaces ⟨0, Nat.zero_lt_succ (m + 3)⟩ (by intro h; cases h)
    exact K.thin_mul hd0 h0
  | m + 1, (a, (b, _)), ⟨k + 2, hk⟩, hx, hfaces => by
    have h0 : K.tcomplex.thin m b :=
      hfaces ⟨0, Nat.zero_lt_succ (m + 3)⟩ (by intro h; cases h)
    have h1 : K.tcomplex.thin m (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) b) :=
      hfaces ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + 2))⟩ (by intro h; cases h)
    have hd0 : K.tcomplex.thin m (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) := by
      have ha0 : K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a =
          K.mul (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 2)⟩ a) b) (K.inv b) := by
        rw [K.mul_assoc, K.mul_inv_cancel, K.mul_one]
      rw [ha0]
      exact K.thin_mul h1 (K.thin_inv h0)
    show K.tcomplex.thin m (K.face ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ a)
    apply K.tcomplex.thin_faces a ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ hx
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact hd0
      | succ j =>
        have hne : (⟨j + 2, Nat.succ_lt_succ hil⟩ : Fin (m + 4)) ≠ ⟨k + 2, hk⟩ := by
          intro h
          apply hi
          exact Fin.ext (Nat.succ_inj.mp (congrArg Fin.val h))
        exact hfaces ⟨j + 2, Nat.succ_lt_succ hil⟩ hne

private def mooreToWBar (K : SimplicialGroup) :
    ∀ (n : Nat), MooreObj K n → WBarCrsObj K n
  | 0, x => (x, PUnit.unit)
  | m + 1, ⟨x, hx⟩ =>
    ⟨(x, wbarBase K (m + 1)), fun i => by
      cases i with
      | mk iv hil =>
        cases iv with
        | zero => rfl
        | succ iv' =>
          cases iv' with
          | zero =>
            show (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x) (K.one m), wbarBase K m) =
              (K.one m, wbarBase K m)
            rw [K.mul_one]
            exact congrArg (fun z => (z, wbarBase K m)) (hx ⟨0, Nat.zero_lt_succ m⟩)
          | succ j =>
            have hjl : j + 1 < m + 1 := Nat.lt_of_succ_lt_succ hil
            show (K.face ⟨j + 1, Nat.lt_succ_of_lt hjl⟩ x,
                wbarFace K ⟨j + 1, Nat.lt_succ_of_lt hjl⟩ (wbarBase K (m + 1))) =
              (K.one m, wbarBase K m)
            have hfx : K.face ⟨j + 1, Nat.lt_succ_of_lt hjl⟩ x = K.one m := hx ⟨j + 1, hjl⟩
            rw [hfx, wbarFace_base K ⟨j + 1, Nat.lt_succ_of_lt hjl⟩]⟩

private def wbarToMoore (K : SimplicialGroup) :
    ∀ (n : Nat), WBarCrsObj K n → MooreObj K n
  | 0, (x, _) => x
  | m + 1, ⟨(x, tail), hy⟩ =>
    ⟨x, fun i => by
      have htail : tail = wbarBase K (m + 1) := hy ⟨0, Nat.zero_lt_succ (m + 1)⟩
      cases i with
      | mk iv hil =>
        cases iv with
        | zero =>
          have h1 := hy ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
          rw [htail] at h1
          change (K.mul (K.face ⟨0, Nat.zero_lt_succ (m + 1)⟩ x) (K.one m), wbarBase K m) =
            (K.one m, wbarBase K m) at h1
          have h1_fst := congrArg Prod.fst h1
          rw [K.mul_one] at h1_fst
          exact h1_fst
        | succ j =>
          have hj := hy ⟨j + 2, Nat.succ_lt_succ hil⟩
          exact congrArg Prod.fst hj⟩

private theorem mooreToWBar_val (K : SimplicialGroup) :
    ∀ (n : Nat) (x : MooreObj K n),
      wbarCrsVal K (mooreToWBar K n x) = mooreToWBarRaw K (mooreVal K x)
  | 0, _ => rfl
  | _ + 1, ⟨_, _⟩ => rfl

private theorem wbarToMoore_left (K : SimplicialGroup) :
    ∀ (n : Nat) (x : MooreObj K n), wbarToMoore K n (mooreToWBar K n x) = x
  | 0, _ => rfl
  | _ + 1, ⟨_, _⟩ => rfl

private theorem mooreToWBar_right (K : SimplicialGroup) :
    ∀ (n : Nat) (y : WBarCrsObj K n), mooreToWBar K n (wbarToMoore K n y) = y
  | 0, (_, PUnit.unit) => rfl
  | m + 1, ⟨(_, tail), hy⟩ => by
    apply Subtype.ext
    have htail : tail = wbarBase K (m + 1) := hy ⟨0, Nat.zero_lt_succ (m + 1)⟩
    exact Prod.ext rfl htail.symm

private theorem bdry_intertwine (K : SimplicialGroup) {n : Nat}
    (x : MooreObj K (n + 1)) (y : WBarCrsObj K (n + 1))
    (hxy : wbarCrsVal K y = mooreToWBarRaw K (mooreVal K x)) :
    wbarCrsBdryVal K y = mooreToWBarRaw K (mooreBdryVal K x) := by
  change wbarFace K (Fin.last (n + 2)) y.val = (K.face (Fin.last (n + 1)) x.val, wbarBase K n)
  have hyval : y.val = (x.val, wbarBase K (n + 1)) := hxy
  rw [hyval]
  show (K.face (Fin.last (n + 1)) x.val,
      wbarFace K (Fin.last (n + 1)) (wbarBase K (n + 1))) =
    (K.face (Fin.last (n + 1)) x.val, wbarBase K n)
  rw [wbarFace_base K (Fin.last (n + 1))]

private theorem cycles_and_boundaries (K : SimplicialGroup) {n : Nat}
    (x : MooreObj K (n + 1)) (y : WBarCrsObj K (n + 1))
    (hxy : wbarCrsVal K y = mooreToWBarRaw K (mooreVal K x)) :
    (mooreBdryVal K x = K.one n ↔ wbarCrsBdryVal K y = wbarBase K (n + 1)) ∧
    ((∃ z : MooreObj K (n + 2), mooreBdryVal K z = mooreVal K x) ↔
      (∃ w : WBarCrsObj K (n + 2), wbarCrsBdryVal K w = wbarCrsVal K y)) := by
  have hb := bdry_intertwine K x y hxy
  constructor
  · rw [hb]
    constructor
    · intro h
      exact Prod.ext h rfl
    · intro h
      exact congrArg Prod.fst h
  · constructor
    · rintro ⟨z, hz⟩
      refine ⟨mooreToWBar K (n + 2) z, ?_⟩
      have hzb := bdry_intertwine K z (mooreToWBar K (n + 2) z) (mooreToWBar_val K (n + 2) z)
      rw [hzb, hz, hxy]
    · rintro ⟨w, hw⟩
      refine ⟨wbarToMoore K (n + 2) w, ?_⟩
      have hwm : wbarCrsVal K w = mooreToWBarRaw K (mooreVal K (wbarToMoore K (n + 2) w)) := by
        have h := mooreToWBar_val K (n + 2) (wbarToMoore K (n + 2) w)
        rw [mooreToWBar_right K (n + 2) w] at h
        exact h
      have hwb := bdry_intertwine K (wbarToMoore K (n + 2) w) w hwm
      have heq : mooreToWBarRaw K (mooreBdryVal K (wbarToMoore K (n + 2) w)) =
          mooreToWBarRaw K (mooreVal K x) := by
        rw [← hwb, hw, hxy]
      exact congrArg Prod.fst heq

private theorem main_proof :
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
  intro K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i j hij x
    exact wbar_face_face K.toSimplicialGroup i j hij x
  · intro n i j hij x
    exact wbar_degen_degen K.toSimplicialGroup i j hij x
  · intro n i j hij x
    exact wbar_face_degen_lt K.toSimplicialGroup i j hij x
  · intro n i x
    exact ⟨wbar_face_degen_eq_left K.toSimplicialGroup i x,
      wbar_face_degen_eq_right K.toSimplicialGroup i x⟩
  · intro n i j hji x
    exact wbar_face_degen_gt K.toSimplicialGroup i j hji x
  · intro n i x
    exact wbar_degen_thin K i x
  · intro n k fs hcompat
    exact wbar_horn_filler K k fs hcompat
  · intro n x k hx hfaces
    exact wbar_thin_faces K x k hx hfaces
  · intro n
    exact ⟨mooreToWBar K.toSimplicialGroup n, wbarToMoore K.toSimplicialGroup n,
      mooreToWBar_val K.toSimplicialGroup n,
      wbarToMoore_left K.toSimplicialGroup n,
      mooreToWBar_right K.toSimplicialGroup n⟩
  · intro n x y hxy
    exact bdry_intertwine K.toSimplicialGroup x y hxy
  · intro n x y hxy
    exact cycles_and_boundaries K.toSimplicialGroup x y hxy

end OMA.S_mo_34193.Proof

theorem OMA.solution : type_of% @OMA.S_mo_34193.main :=
  OMA.S_mo_34193.Proof.main_proof
