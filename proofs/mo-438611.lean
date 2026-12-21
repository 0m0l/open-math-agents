import OMAStatements.S_mo_438611
import Mathlib

-- Problem: mo-438611
-- Upstream: https://mathoverflow.net/questions/438611
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H438611
open OMA.S_mo_438611

theorem neg_add' (B : AbGroup) (x y : B.carrier) (h : B.add x y = B.zero) : y = B.neg x := by
  have h1 : B.add (B.neg x) (B.add x y) = B.neg x := by rw [h, B.add_zero]
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1

theorem add_neg' (B : AbGroup) (x : B.carrier) : B.add x (B.neg x) = B.zero := by
  rw [B.add_comm, B.add_left_neg]

theorem sub_eq (B : AbGroup) (x y : B.carrier) (h : B.add x (B.neg y) = B.zero) : x = y := by
  have h1 : B.add (B.add x (B.neg y)) y = y := by rw [h, B.zero_add]
  rw [B.add_assoc, B.add_left_neg, B.add_zero] at h1
  exact h1

theorem add4 (B : AbGroup) (a b c d : B.carrier) :
    B.add (B.add a b) (B.add c d) = B.add (B.add a c) (B.add b d) := by
  rw [B.add_assoc, B.add_assoc, ← B.add_assoc b c d, B.add_comm b c, B.add_assoc c b d]

theorem map_zero' (A B : AbGroup) (f : A.carrier → B.carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h1 := h A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (fun z => B.add (B.neg (f A.zero)) z) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

/-- A homomorphism from additivity alone. -/
def mkHom (A B : AbGroup) (f : A.carrier → B.carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : AbHom A B where
  toFun := f
  map_add := h
  map_zero := map_zero' A B f h
  map_neg := fun x => by
    apply neg_add'
    rw [← h, add_neg', map_zero' A B f h]

theorem finSum_add (B : AbGroup) : ∀ (m : Nat) (v w : Fin m → B.carrier),
    finSumAux B m (fun i => B.add (v i) (w i)) = B.add (finSumAux B m v) (finSumAux B m w)
  | 0, _, _ => (B.zero_add _).symm
  | m + 1, v, w => by
    show B.add (finSumAux B m _) _ = B.add (B.add _ _) (B.add _ _)
    rw [finSum_add B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), add4]

theorem finSum_map (B C : AbGroup) (h : AbHom B C) : ∀ (m : Nat) (v : Fin m → B.carrier),
    h.toFun (finSumAux B m v) = finSumAux C m (fun i => h.toFun (v i))
  | 0, _ => h.map_zero
  | m + 1, v => by
    show h.toFun (B.add (finSumAux B m _) _) = C.add (finSumAux C m _) _
    rw [h.map_add, finSum_map B C h m]

def sumHom (r : Nat) (A : Fin (r + 1) → AbGroup) (B : AbGroup)
    (f : (k : Fin (r + 1)) → AbHom (A k) B) : AbHom (FinDirectSum r A) B :=
  mkHom _ _ (sumMap r A B f) (fun x y => by
    show finSumAux B (r+1) (fun k => (f k).toFun ((A k).add (x k) (y k))) = _
    have e : (fun k => (f k).toFun ((A k).add (x k) (y k))) =
      (fun k => B.add ((f k).toFun (x k)) ((f k).toFun (y k))) :=
      funext fun k => (f k).map_add _ _
    rw [e, finSum_add]; rfl)

def dsum (r : Nat) (A B : Fin (r + 1) → AbGroup) (f : ∀ k, AbHom (A k) (B k)) :
    AbHom (FinDirectSum r A) (FinDirectSum r B) :=
  mkHom _ _ (fun x k => (f k).toFun (x k)) (fun _ _ => funext fun k => (f k).map_add _ _)

theorem dsum_exact (r : Nat) (A B C : Fin (r + 1) → AbGroup) (f : ∀ k, AbHom (A k) (B k))
    (g : ∀ k, AbHom (B k) (C k)) (h : ∀ k, ExactAt (f k) (g k)) :
    ExactAt (dsum r A B f) (dsum r B C g) := by
  constructor
  · intro a
    exact funext fun k => (h k).1 (a k)
  · intro b hb
    have h1 : ∀ k, ∃ a, (f k).toFun a = b k := fun k => (h k).2 (b k) (congrFun hb k)
    exact ⟨fun k => Classical.choose (h1 k), funext fun k => Classical.choose_spec (h1 k)⟩

theorem square (r : Nat) (A A' : Fin (r + 1) → AbGroup) (B B' : AbGroup)
    (f : ∀ k, AbHom (A k) B) (f' : ∀ k, AbHom (A' k) B') (a : ∀ k, AbHom (A k) (A' k))
    (b : AbHom B B') (h : ∀ k x, b.toFun ((f k).toFun x) = (f' k).toFun ((a k).toFun x))
    (x : (FinDirectSum r A).carrier) :
    b.toFun ((sumHom r A B f).toFun x) = (sumHom r A' B' f').toFun ((dsum r A A' a).toFun x) := by
  show b.toFun (finSumAux B (r+1) (fun k => (f k).toFun (x k))) =finSumAux B' (r+1) (fun k => (f' k).toFun ((a k).toFun (x k)))
  rw [finSum_map]
  exact congrArg _ (funext fun k => h k (x k))

theorem five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (a1 : AbHom A1 A2) (a2 : AbHom A2 A3) (a3 : AbHom A3 A4) (a4 : AbHom A4 A5)
    (b1 : AbHom B1 B2) (b2 : AbHom B2 B3) (b3 : AbHom B3 B4) (b4 : AbHom B4 B5)
    (f1 : AbHom A1 B1) (f2 : AbHom A2 B2) (f3 : AbHom A3 B3) (f4 : AbHom A4 B4) (f5 : AbHom A5 B5)
    (s1 : ∀ x, b1.toFun (f1.toFun x) = f2.toFun (a1.toFun x))
    (s2 : ∀ x, b2.toFun (f2.toFun x) = f3.toFun (a2.toFun x))
    (s3 : ∀ x, b3.toFun (f3.toFun x) = f4.toFun (a3.toFun x))
    (s4 : ∀ x, b4.toFun (f4.toFun x) = f5.toFun (a4.toFun x))
    (ea2 : ExactAt a1 a2) (ea3 : ExactAt a2 a3) (ea4 : ExactAt a3 a4)
    (eb2 : ExactAt b1 b2) (eb3 : ExactAt b2 b3) (eb4 : ExactAt b3 b4)
    (h1 : IsBijective f1.toFun) (h2 : IsBijective f2.toFun) (h4 : IsBijective f4.toFun)
    (h5 : IsBijective f5.toFun) : IsBijective f3.toFun := by
  have ker : ∀ x, f3.toFun x = B3.zero → x = A3.zero := by
    intro x hx
    have h : a3.toFun x = A4.zero := by
      apply h4.1
      rw [← s3, hx, b3.map_zero, f4.map_zero]
    obtain ⟨y, rfl⟩ := ea3.2 x h
    rw [← s2] at hx
    obtain ⟨z, hz⟩ := eb2.2 _ hx
    obtain ⟨w, rfl⟩ := h1.2 z
    rw [s1] at hz
    rw [← h2.1 _ _ hz]
    exact ea2.1 w
  constructor
  · intro x y hxy
    apply sub_eq
    apply ker
    rw [f3.map_add, f3.map_neg, hxy, add_neg']
  · intro y
    obtain ⟨u, hu⟩ := h4.2 (b3.toFun y)
    have h : a4.toFun u = A5.zero := by
      apply h5.1
      rw [← s4, hu, eb4.1, f5.map_zero]
    obtain ⟨x, rfl⟩ := ea4.2 u h
    have h' : b3.toFun (B3.add y (B3.neg (f3.toFun x))) = B4.zero := by
      rw [b3.map_add, b3.map_neg, s3, hu, add_neg']
    obtain ⟨v, hv⟩ := eb3.2 _ h'
    obtain ⟨w, rfl⟩ := h2.2 v
    rw [s2] at hv
    refine ⟨A3.add (a2.toFun w) x, ?_⟩
    rw [f3.map_add, hv, B3.add_assoc, B3.add_left_neg, B3.add_zero]

def sdelta (S : DeligneCohomologySystem) (m m' p : Int) (h : m = m' - 1) :
    AbHom (S.H_dR m p) (S.H_D m' p) :=
  mkHom _ _ (fun x => (S.delta m' p).toFun (cast (by rw [h]) x))
    (by subst h; exact (S.delta m' p).map_add)

theorem sdelta_dR (S : DeligneCohomologySystem) (m m' p : Int) (h : m = m' - 1) :
    ExactAt (S.beta m p) (sdelta S m m' p h) := by
  subst h; exact S.exact_at_dR m' p

theorem sdelta_D (S : DeligneCohomologySystem) (m m' p : Int) (h : m = m' - 1) :
    ExactAt (sdelta S m m' p h) (S.alpha m' p) := by
  subst h; exact S.exact_at_D m' p

theorem pbf (r : Nat) (P : ProjectiveBundleDeligneData r) (n p : Int) :
    IsBijective (delignePBFMap P n p) := by
  have hk : ∀ k : Fin (r+1), (n - 1) - 2 * (k.val : Int) = (n - 2 * (k.val : Int)) - 1 := by
    intro k; omega
  exact five
    (dsum r _ _ (fun k => P.base.beta ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))))
    (dsum r _ _ (fun k => sdelta P.base _ (n - 2 * (k.val : Int)) (p - (k.val : Int)) (hk k)))
    (dsum r _ _ (fun k => P.base.alpha (n - 2 * (k.val : Int)) (p - (k.val : Int))))
    (dsum r _ _ (fun k => P.base.beta (n - 2 * (k.val : Int)) (p - (k.val : Int))))
    (P.bundle.beta (n-1) p) (P.bundle.delta n p) (P.bundle.alpha n p) (P.bundle.beta n p)
    (sumHom r _ _ (P.psi_B (n-1) p)) (sumHom r _ _ (P.psi_dR (n-1) p))
    (sumHom r _ _ (P.psi_D n p)) (sumHom r _ _ (P.psi_B n p)) (sumHom r _ _ (P.psi_dR n p))
    (square r _ _ _ _ _ _ _ _ (P.comm_beta (n-1) p))
    (square r _ _ _ _ _ _ _ _ (P.comm_delta n p))
    (square r _ _ _ _ _ _ _ _ (P.comm_alpha n p))
    (square r _ _ _ _ _ _ _ _ (P.comm_beta n p))
    (dsum_exact r _ _ _ _ _ (fun k => sdelta_dR _ _ _ _ _))
    (dsum_exact r _ _ _ _ _ (fun k => sdelta_D _ _ _ _ _))
    (dsum_exact r _ _ _ _ _ (fun k => P.base.exact_at_B _ _))
    (P.bundle.exact_at_dR n p) (P.bundle.exact_at_D n p) (P.bundle.exact_at_B n p)
    (P.betti_pbf (n-1) p) (P.dR_pbf (n-1) p) (P.betti_pbf n p) (P.dR_pbf n p)

def Zg : AbGroup where
  carrier := Int
  zero := (0 : Int)
  add := fun x y => Int.add x y
  neg := fun x => Int.neg x
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

def Ug : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

def zeroHom (A B : AbGroup) : AbHom A B :=
  mkHom A B (fun _ => B.zero) (fun _ _ => (B.zero_add _).symm)

def idHom (A : AbGroup) : AbHom A A := mkHom A A (fun x => x) (fun _ _ => rfl)

def sys (A : AbGroup) : DeligneCohomologySystem where
  H_B := fun _ _ => A
  H_dR := fun _ _ => Ug
  H_D := fun _ _ => A
  beta := fun _ _ => zeroHom A Ug
  delta := fun _ _ => zeroHom Ug A
  alpha := fun _ _ => idHom A
  exact_at_dR := fun _ _ => ⟨fun _ => rfl, fun _ _ => ⟨A.zero, rfl⟩⟩
  exact_at_D := fun _ _ => ⟨fun _ => rfl, fun _ h => ⟨(), h.symm⟩⟩
  exact_at_B := fun _ _ => ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩

def incl (r : Nat) (k : Fin (r+1)) : AbHom Zg (FinDirectSum r (fun _ => Zg)) :=
  mkHom _ _ (fun z j => if k.val = j.val then z else Zg.zero) (fun x y => funext fun j => by
    show (if k.val = j.val then Zg.add x y else Zg.zero) =
      Zg.add (if k.val = j.val then x else Zg.zero) (if k.val = j.val then y else Zg.zero)
    by_cases h : k.val = j.val
    · simp only [if_pos h]
    · simp only [if_neg h]; exact (Zg.zero_add _).symm)

theorem finSum_apply (r : Nat) (A : Fin (r+1) → AbGroup) (j : Fin (r+1)) : ∀ (m : Nat)
    (v : Fin m → (FinDirectSum r A).carrier),
    finSumAux (FinDirectSum r A) m v j = finSumAux (A j) m (fun i => v i j)
  | 0, _ => rfl
  | m + 1, v => by
    show (A j).add (finSumAux (FinDirectSum r A) m _ j) _ = (A j).add _ _
    rw [finSum_apply r A j m]

theorem finSum_single (B : AbGroup) (j : Nat) (c : B.carrier) : ∀ (m : Nat) (v : Fin m → B.carrier),
    (∀ i, i.val ≠ j → v i = B.zero) → (∀ i, i.val = j → v i = c) →
    finSumAux B m v = if j < m then c else B.zero
  | 0, _, _, _ => by rw [if_neg (Nat.not_lt_zero j)]; rfl
  | m + 1, v, h0, h1 => by
    show B.add (finSumAux B m _) _ = _
    rw [finSum_single B j c m _ (fun i hi => h0 _ hi) (fun i hi => h1 _ hi)]
    by_cases h : m = j
    · rw [h1 ⟨m, Nat.lt_succ_self m⟩ h, if_neg (by omega), if_pos (by omega), B.zero_add]
    · rw [h0 ⟨m, Nat.lt_succ_self m⟩ h, B.add_zero]
      by_cases h' : j < m
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]

theorem incl_sum (r : Nat) (x : (FinDirectSum r (fun _ => Zg)).carrier) :
    sumMap r (fun _ => Zg) (FinDirectSum r (fun _ => Zg)) (incl r) x = x := by
  funext j
  show finSumAux (FinDirectSum r (fun _ => Zg)) (r+1) _ j = _
  rw [finSum_apply, finSum_single Zg j.val (x j), if_pos j.isLt]
  · intro i hi
    exact if_neg hi
  · intro i hi
    have : i = j := Fin.ext hi
    subst this
    exact if_pos rfl

theorem incl_bij (r : Nat) :
    IsBijective (sumMap r (fun _ => Zg) (FinDirectSum r (fun _ => Zg)) (incl r)) :=
  ⟨fun x y h => by rw [incl_sum, incl_sum] at h; exact h, fun y => ⟨y, incl_sum r y⟩⟩

theorem unit_bij (r : Nat) :
    IsBijective (sumMap r (fun _ => Ug) Ug (fun _ => idHom Ug)) :=
  ⟨fun _ _ _ => funext fun _ => rfl, fun _ => ⟨fun _ => (), rfl⟩⟩

def model (r : Nat) : ProjectiveBundleDeligneData r where
  base := sys Zg
  bundle := sys (FinDirectSum r (fun _ => Zg))
  psi_B := fun _ _ k => incl r k
  psi_dR := fun _ _ _ => idHom Ug
  psi_D := fun _ _ k => incl r k
  comm_beta := fun _ _ _ _ => rfl
  comm_delta := fun _ _ k _ => (incl r k).map_zero.symm
  comm_alpha := fun _ _ _ _ => rfl
  betti_pbf := fun _ _ => incl_bij r
  dR_pbf := fun _ _ => unit_bij r

end OMA.H438611

theorem OMA.solution : type_of% @OMA.S_mo_438611.main := by
  refine ⟨fun r P n p => ⟨⟨OMA.H438611.sumHom r _ _ (P.psi_D n p), rfl⟩, OMA.H438611.pbf r P n p⟩,
    fun r P n => OMA.H438611.pbf r P n n, fun r => ⟨OMA.H438611.model r, fun k => ?_⟩⟩
  refine ⟨fun _ => (1 : Int), fun h => ?_⟩
  have h1 : (1 : Int) = 0 := congrFun h k
  exact absurd h1 (by decide)
