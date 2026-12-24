import OMAStatements.S_mo_238033
import Mathlib.Tactic.Ring

open OMA.S_mo_238033

namespace DiskProof

variable {k : Type} [CommRing k]

lemma mulNil (f g : List Bool → k) : diskMul f g [] = f [] * g [] := by
  simp [diskMul, splits, sumList]

lemma mulCons (f g : List Bool → k) (b : Bool) (w : List Bool) :
    diskMul f g (b :: w) =
      f [] * g (b :: w) + diskMul (fun u => f (b :: u)) g w := by
  simp [diskMul, splits, sumList, Function.comp_def]

lemma mulLin (a : k) (f g h : List Bool → k) (w : List Bool) :
    diskMul (fun u => a * f u + g u) h w =
      a * diskMul f h w + diskMul g h w := by
  induction w generalizing f g with
  | nil => simp only [mulNil]; ring
  | cons b w ih => simp only [mulCons, ih]; ring

lemma mulZero (g : List Bool → k) (w : List Bool) :
    diskMul (fun _ => 0) g w = 0 := by
  induction w with
  | nil => simp [mulNil]
  | cons b w ih => simp [mulCons, ih]

lemma mulScale (a : k) (f g : List Bool → k) (w : List Bool) :
    diskMul (fun u => a * f u) g w = a * diskMul f g w := by
  simpa [mulZero] using mulLin a f (fun _ => 0) g w

lemma assoc (f g h : List Bool → k) (w : List Bool) :
    diskMul (diskMul f g) h w = diskMul f (diskMul g h) w := by
  induction w generalizing f with
  | nil => simp only [mulNil, mul_assoc]
  | cons b w ih => simp only [mulCons, mulNil, mulLin, ih]; ring

lemma units (f : List Bool → k) (w : List Bool) :
    diskMul diskOne f w = f w ∧ diskMul f diskOne w = f w := by
  induction w generalizing f with
  | nil => simp [mulNil, diskOne]
  | cons b w ih => simp [mulCons, diskOne, mulZero, (ih (fun u => f (b :: u))).2]

lemma signAdd (i j : Nat) :
    koszulSign k (i + j) = koszulSign k i * koszulSign k j := by
  unfold koszulSign
  split_ifs <;> first | omega | simp

lemma signSucc (i : Nat) : koszulSign k (i + 1) = -koszulSign k i := by
  rw [signAdd]
  simp [koszulSign]

variable (m : Nat)

lemma diffLin (a : k) (f g : List Bool → k) (w : List Bool) :
    diskDiff m (fun u => a * f u + g u) w =
      a * diskDiff m f w + diskDiff m g w := by
  induction w generalizing f g with
  | nil => simp [diskDiff]
  | cons b w ih => cases b <;> simp only [diskDiff, ih] <;> ring

lemma diffZero (w : List Bool) : diskDiff m (fun _ => (0 : k)) w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [diskDiff, ih]

lemma diffScale (a : k) (f : List Bool → k) (w : List Bool) :
    diskDiff m (fun u => a * f u) w = a * diskDiff m f w := by
  simpa [diffZero] using diffLin m a f (fun _ => 0) w

lemma diffTrue (f : List Bool → k) (w : List Bool) :
    diskDiff m f (true :: w) =
      koszulSign k m * diskDiff m (fun u => f (true :: u)) w + f (false :: w) := by
  rw [diskDiff, add_comm]

lemma diffFalse (f : List Bool → k) (w : List Bool) :
    diskDiff m f (false :: w) =
      koszulSign k (m + 1) * diskDiff m (fun u => f (false :: u)) w := by
  rw [diskDiff]

lemma diffSq (f : List Bool → k) (w : List Bool) :
    diskDiff m (diskDiff m f) w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [diskDiff, diffScale, ih]
    · simp only [diffTrue, diffFalse, diffLin, ih, signSucc]
      ring

lemma leibniz (f g : List Bool → k) (w : List Bool) :
    diskDiff m (diskMul f g) w = diskMul (diskDiff m f) g w +
      diskMul (fun u => koszulSign k (wordDeg m u) * f u) (diskDiff m g) w := by
  induction w generalizing f with
  | nil => simp [diskDiff, mulNil]
  | cons b w ih =>
    have s (u : List Bool) :
        koszulSign k (wordDeg m (b :: u)) * f (b :: u) =
          koszulSign k (genDeg m b) * (koszulSign k (wordDeg m u) * f (b :: u)) := by
      rw [wordDeg, signAdd, mul_assoc]
    have z : koszulSign k 0 = 1 := rfl
    simp only [mulCons, s, mulScale]
    simp only [wordDeg, z, show diskDiff m f [] = 0 by rfl]
    cases b
    · simp only [diskDiff, mulCons, diffLin, ih, genDeg, mulScale]
      ring
    · simp only [diffTrue,
        mulCons, diffLin, ih, genDeg, mulLin]
      ring

lemma homotopy (f : List Bool → k) (w : List Bool) :
    diskDiff m (diskHomotopy f) w + diskHomotopy (diskDiff m f) w =
      if w = [] then 0 else f w := by
  cases w with
  | nil => simp [diskDiff, diskHomotopy]
  | cons b w => cases b <;> simp [diskDiff, diskHomotopy, signSucc, diffZero]

lemma exactness (f : List Bool → k) (hf : ∀ w, diskDiff m f w = 0)
    (h0 : f [] = 0) (w : List Bool) : diskDiff m (diskHomotopy f) w = f w := by
  have h := homotopy m f w
  rw [show diskDiff m f = fun _ => 0 from funext hf] at h
  cases w with
  | nil => simp [diskDiff, h0]
  | cons b w => cases b <;> simpa [diskHomotopy] using h

end DiskProof

namespace ComplexProof

lemma addZero {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {p : X → Y}
    (h : ∀ x y, p (x + y) = p x + p y) : p 0 = 0 := by
  apply add_right_cancel (b := p 0)
  rw [← h, zero_add, zero_add]

lemma addSub {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {p : X → Y}
    (h : ∀ x y, p (x + y) = p x + p y) (x y : X) : p (x - y) = p x - p y := by
  apply add_right_cancel (b := p y)
  rw [← h, sub_add_cancel, sub_add_cancel]

variable {k : Type} [CommRing k]
  {A B : Nat → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
  {dA : ∀ n, A (n + 1) → A n} {dB : ∀ n, B (n + 1) → B n}
  {f : ∀ n, A n → B n}

lemma boundaryCycle (ha : IsNonPosComplex (k := k) A dA) (n : Nat) (x : A (n + 1)) :
    IsCocycle dA n (dA n x) := by
  cases n with
  | zero => trivial
  | succ n => exact ha.2.2 n x

lemma mapCycle (hf : IsCochainMap (k := k) A B dA dB f) {n : Nat} {x : A n}
    (hx : IsCocycle dA n x) : IsCocycle dB n (f n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    change dA n x = 0 at hx
    change dB n (f (n + 1) x) = 0
    rw [← hf.2.2, hx, addZero (hf.1 n)]

lemma cycleAddBoundary (ha : IsNonPosComplex (k := k) A dA) {n : Nat}
    {x : A n} (hx : IsCocycle dA n x) (w : A (n + 1)) :
    IsCocycle dA n (x + dA n w) := by
  cases n with
  | zero => trivial
  | succ n =>
    change dA n x = 0 at hx
    change dA n (x + dA (n + 1) w) = 0
    rw [ha.1, hx, ha.2.2, zero_add]

lemma liftJ (ha : IsNonPosComplex (k := k) A dA)
    (hb : IsNonPosComplex (k := k) B dB) (hf : IsCochainMap (k := k) A B dA dB f) :
    HasRLPAgainstJ dA dB f ↔ IsFibration f := by
  constructor
  · intro h n y
    obtain ⟨x, _, _, _, e, _⟩ := h n y _ rfl (boundaryCycle hb n y)
    exact ⟨x, e⟩
  · rintro h n y _ rfl _
    obtain ⟨x, rfl⟩ := h n y
    exact ⟨x, _, rfl, boundaryCycle ha n x, rfl, hf.2.2 n x⟩

lemma liftI (ha : IsNonPosComplex (k := k) A dA)
    (hb : IsNonPosComplex (k := k) B dB) (hf : IsCochainMap (k := k) A B dA dB f) :
    HasRLPAgainstI dA dB f ↔ IsFibration f ∧ IsQuasiIso dA dB f := by
  constructor
  · intro h
    have lift (n : Nat) (y : B n) (hy : IsCocycle dB n y) :
        ∃ x, IsCocycle dA n x ∧ f n x = y := by
      cases n with
      | zero =>
        obtain ⟨x, e⟩ := h.1 y
        exact ⟨x, trivial, e⟩
      | succ n =>
        have hz : IsCocycle dA n 0 := by
          rw [← addZero (ha.1 n)]
          exact boundaryCycle ha n 0
        obtain ⟨x, dx, e⟩ := h.2 n 0 y hz (by rw [addZero (hf.1 n)]; exact hy)
        exact ⟨x, dx, e⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n y
      obtain ⟨z, hz, e⟩ := lift n _ (boundaryCycle hb n y)
      obtain ⟨x, _, ex⟩ := h.2 n z y hz e.symm
      exact ⟨x, ex⟩
    · rintro n z hz ⟨y, ey⟩
      obtain ⟨x, dx, _⟩ := h.2 n z y hz ey
      exact ⟨x, dx⟩
    · intro n y hy
      obtain ⟨x, hx, e⟩ := lift n y hy
      exact ⟨x, hx, 0, by rw [addZero (hb.1 n), add_zero, e]⟩
  · rintro ⟨fib, q⟩
    have lift (n : Nat) (y : B n) (hy : IsCocycle dB n y) :
        ∃ x, IsCocycle dA n x ∧ f n x = y := by
      obtain ⟨x, hx, w, hw⟩ := q.2 n y hy
      obtain ⟨v, rfl⟩ := fib n w
      exact ⟨_, cycleAddBoundary ha hx v, by rw [hf.1, hf.2.2, ← hw]⟩
    constructor
    · intro y
      obtain ⟨x, _, e⟩ := lift 0 y trivial
      exact ⟨x, e⟩
    · intro n z y hz ey
      obtain ⟨x, dx⟩ := q.1 n z hz ⟨y, ey⟩
      have hc : IsCocycle dB (n + 1) (y - f (n + 1) x) := by
        change dB n (y - f (n + 1) x) = 0
        rw [addSub (hb.1 n), ey, ← hf.2.2, dx, sub_self]
      obtain ⟨v, hv, e⟩ := lift _ _ hc
      change dA n v = 0 at hv
      exact ⟨v + x, by rw [ha.1, hv, zero_add, dx], by rw [hf.1, e, sub_add_cancel]⟩

lemma cycleSub (ha : IsNonPosComplex (k := k) A dA) {n : Nat}
    {x y : A n} (hx : IsCocycle dA n x) (hy : IsCocycle dA n y) :
    IsCocycle dA n (x - y) := by
  cases n with
  | zero => trivial
  | succ n =>
    change dA n x = 0 at hx
    change dA n y = 0 at hy
    change dA n (x - y) = 0
    rw [addSub (ha.1 n), hx, hy, sub_self]

end ComplexProof

open DiskProof ComplexProof

theorem OMA.solution : type_of% @OMA.S_mo_238033.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ m
    exact ⟨DiskProof.assoc, units, diffSq m, leibniz m, homotopy m, exactness m⟩
  · intro k _ A B _ _ _ _ dA dB f ha hb hf
    exact liftJ ha hb hf
  · intro k _ A B _ _ _ _ dA dB f ha hb hf
    exact liftI ha hb hf
  · intro k _ A B C _ _ _ _ _ _ dA dB dC f g hb hc hf hg
    refine ⟨?_, ?_, ?_⟩
    · intro qf qg
      constructor
      · intro n x hx h
        exact qf.1 n x hx (qg.1 n _ (mapCycle hf hx) h)
      · intro n z hz
        obtain ⟨y, hy, v, ev⟩ := qg.2 n z hz
        obtain ⟨x, hx, w, ew⟩ := qf.2 n y hy
        refine ⟨x, hx, g (n + 1) w + v, ?_⟩
        rw [ev, ew, hg.1, hg.2.2, hc.1, add_assoc]
    · intro qf qgf
      constructor
      · rintro n y hy ⟨v, ev⟩
        obtain ⟨x, hx, w, ew⟩ := qf.2 n y hy
        have h : IsCoboundary dC n (g n (f n x)) := by
          refine ⟨v - g (n + 1) w, ?_⟩
          rw [addSub (hc.1 n), ev, ew, hg.1, hg.2.2, add_sub_cancel_right]
        obtain ⟨u, eu⟩ := qgf.1 n x hx h
        exact ⟨f (n + 1) u + w, by rw [hb.1, ← hf.2.2, eu, ← ew]⟩
      · intro n z hz
        obtain ⟨x, hx, w, ew⟩ := qgf.2 n z hz
        exact ⟨_, mapCycle hf hx, w, ew⟩
    · intro qg qgf
      constructor
      · rintro n x hx ⟨w, ew⟩
        apply qgf.1 n x hx
        exact ⟨g (n + 1) w, by rw [← hg.2.2, ew]⟩
      · intro n y hy
        obtain ⟨x, hx, v, ev⟩ := qgf.2 n _ (mapCycle hg hy)
        have h : IsCoboundary dC n (g n (y - f n x)) := by
          refine ⟨v, ?_⟩
          rw [addSub (hg.1 n), ev, add_comm, add_sub_cancel_right]
        obtain ⟨w, ew⟩ := qg.1 n _ (cycleSub hb hy (mapCycle hf hx)) h
        exact ⟨x, hx, w, by rw [ew, add_comm, sub_add_cancel]⟩
  · intro k _ A B A' B' _ _ _ _ _ _ _ _ dA dB dA' dB' f g iA rA iB rB
    intro hiA hrA hiB hrB h
    obtain ⟨ra, rb, inc, ret⟩ := h
    constructor
    · intro q
      constructor
      · rintro n x hx ⟨w, ew⟩
        have b : IsCoboundary dB n (f n (iA n x)) :=
          ⟨iB (n + 1) w, by rw [← hiB.2.2, ew, inc]⟩
        obtain ⟨v, ev⟩ := q.1 n _ (mapCycle hiA hx) b
        exact ⟨rA (n + 1) v, by rw [← hrA.2.2, ev, ra]⟩
      · intro n y hy
        obtain ⟨x, hx, w, ew⟩ := q.2 n _ (mapCycle hiB hy)
        refine ⟨_, mapCycle hrA hx, rB (n + 1) w, ?_⟩
        have e := congrArg (rB n) ew
        rwa [rb, hrB.1, ret, hrB.2.2] at e
    · intro fib n y
      obtain ⟨x, ex⟩ := fib n (iB (n + 1) y)
      exact ⟨rA (n + 1) x, by rw [← ret, ex, rb]⟩
  · intro I N M ι h u v e
    exact funext fun i => h _ _ (congrFun e i)
  · intro F G mapF mapG hF hG N M ι h
    exact hF _ _ (mapG ι) (hG N M ι h)
  · intro F G mapF mapG inc ret r natural hG N M ι h u v e
    have eq : inc N u = inc N v := by
      apply hG N M ι h
      exact (natural N M ι u).trans ((congrArg (inc M) e).trans (natural N M ι v).symm)
    simpa only [r] using congrArg (ret N) eq
