import OMAReductions.R_arxiv_1807_06436_R1
import Mathlib

-- Credit: @qtyan0721
-- Written with OpenAI Codex assistance.
-- The complement bound follows for every order at least six by the
-- single-cycle induction, vertex extension, and six-vertex certificates.
namespace LOS586
section
section
namespace NG.Local
structure Radii (R : Type) [Zero R] [Add R] [LE R] : Prop where
  refl (a : R) : a ≤ a
  trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c
  assoc (a b c : R) : (a + b) + c = a + (b + c)
  comm (a b : R) : a + b = b + a
  add0 (a : R) : a + 0 = a
  mono {a b : R} (c : R) : a ≤ b → a + c ≤ b + c
  cancel {a b : R} (c : R) : a + c ≤ b + c → a ≤ b
variable {R : Type} [Zero R] [Add R] [LE R]
theorem descent (o : Radii R) (d d' r s : R)
    (opt : r + r + d ≤ s + s + d') (step : d' ≤ r + d)
    (gain : s + s + s ≤ r) : r ≤ 0 := by
  have h : s + s + d' ≤ s + s + (r + d) := by
    rw [o.comm (s+s) d', o.comm (s+s) (r+d)]
    exact o.mono _ step
  have k := o.trans opt h
  rw [o.assoc r r d] at k
  have j := o.cancel (r+d) k
  have v := o.trans gain j
  rw [o.comm (s+s) s] at v
  have u : s ≤ 0 := o.cancel (s+s) (by
    rw [o.comm 0 (s+s), o.add0]
    exact v)
  exact o.trans j (o.trans (o.mono s u) (by rw [o.comm, o.add0]; exact u))
variable {E F : Type} [Add E] [Add F] [Zero F]
theorem solve (o : Radii R) (d e : E → R) (n : F → R)
    (c : E) (radius : R) (f L : E → F)
    (dc : d c = 0)
    (pos : ∀ y, 0 ≤ n y) (sep : ∀ y, n y ≤ 0 → y = 0)
    (move : ∀ x h, d (x+h) ≤ e h + d x)
    (right : ∀ y, ∃ h, y + L h = 0 ∧ e h ≤ n y)
    (strict : ∀ x h, d x ≤ radius → d (x+h) ≤ radius → f x + L h = 0 →
      n (f (x+h)) + n (f (x+h)) + n (f (x+h)) ≤ e h)
    (start : n (f c) + n (f c) ≤ radius)
    (compactMin : ∃ x, d x ≤ radius ∧ ∀ z, d z ≤ radius →
      n (f x) + n (f x) + d x ≤ n (f z) + n (f z) + d z) :
    ∃ x, d x ≤ radius ∧ f x = 0 := by
  have hc : d c ≤ radius := by
    rw [dc]
    have v := o.mono (n (f c)) (pos (f c))
    rw [o.comm 0, o.add0] at v
    exact o.trans (pos _) (o.trans v start)
  obtain ⟨x, hx, hop⟩ := compactMin
  obtain ⟨h, hsolve, hcost⟩ := right (f x)
  have near := hop c hc
  rw [dc, o.add0] at near
  have step := o.trans (move x h) (o.mono (d x) hcost)
  have inBall : d (x+h) ≤ radius := by
    have v := o.mono (n (f x)) (pos (f x))
    rw [o.comm 0, o.add0] at v
    exact o.trans step (o.trans (o.mono (d x) v) (o.trans near start))
  refine ⟨x, hx, sep _ ?_⟩
  exact descent o _ _ _ _ (hop _ inBall) step
    (o.trans (strict x h hx inBall hsolve) hcost)
end NG.Local
end
section
namespace NG.Local
variable {E R : Type} [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R]
structure NormLaws (n : E → R) : Prop where
  n0 : n 0 = 0
  pos : ∀ x, 0 ≤ n x
  sep : ∀ x, n x ≤ 0 → x = 0
  neg : ∀ x, n (-x) = n x
  triangle : ∀ x y, n (x+y) ≤ n y + n x
  cancel : ∀ x : E, x + -x = 0
  negInj : ∀ x y : E, -x = -y → x = y
  subZero : ∀ x y : E, x + -y = 0 → x = y
  leftzero : ∀ x : E, 0 + x = x
  reassoc : ∀ x y z : E, ((x+y)+z) + -(x+z) = y
def Third (n : E → R) (F : E → E) (r : R) :=
  ∀ x h, n x ≤ r → n (x+h) ≤ r →
    let z := n (F (x+h) + -(F x + h))
    z + z + z ≤ n h
def Extreme (n : E → R) (F : E → E) (r : R) :=
  ∀ t : E, ∃ x, n x ≤ r ∧ ∀ z, n z ≤ r →
    n (F x + -t) + n (F x + -t) + n x ≤
    n (F z + -t) + n (F z + -t) + n z
theorem inverseOnBall (o : Radii R) (n : E → R) (p : NormLaws n)
    (F : E → E) (f0 : F 0 = 0) (r : R) (strict : Third n F r)
    (minimum : Extreme n F r) (t : E) (small : n t + n t ≤ r) :
    ∃ x, n x ≤ r ∧ F x = t := by
  let f := fun x => F x + -t
  have error (x h : E) (hx : n x ≤ r) (hxh : n (x+h) ≤ r)
      (cancel : f x + h = 0) :
      n (f (x+h)) + n (f (x+h)) + n (f (x+h)) ≤ n h := by
    have a := strict x h hx hxh
    have b : F x + h = t := by
      have q := p.reassoc (F x) (-t) h
      change (F x + -t) + h = 0 at cancel
      rw [cancel,p.leftzero] at q
      exact p.negInj _ _ q
    rw [b] at a
    exact a
  obtain ⟨x,hx,z⟩ :=
    solve o n n n 0 r f (fun x => x) p.n0 p.pos p.sep p.triangle
      (fun y => ⟨-y,p.cancel y,by rw [p.neg]; exact o.refl _⟩) error
      (by simpa only [f, f0, p.leftzero, p.neg] using small) (minimum t)
  exact ⟨x,hx,p.subZero _ _ z⟩
end NG.Local
end
section
namespace Augment
class Scalar (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K] : Prop where
  o_ne : (1 : K) ≠ 0
  acm : ∀ a b : K, a + b = b + a
  aas : ∀ a b c : K, (a + b) + c = a + (b + c)
  arz : ∀ a : K, a + 0 = a
  ari : ∀ a : K, a + -a = 0
  mcm : ∀ a b : K, a * b = b * a
  mas : ∀ a b c : K, (a * b) * c = a * (b * c)
  mrz : ∀ a : K, a * 0 = 0
  mro : ∀ a : K, a * 1 = a
  mad : ∀ a b c : K, a * (b+c) = a*b + a*c
  solve : ∀ b a : K, b ≠ 0 → ∃ c : K, c*b = a
  avoid : ∀ l : List K, ∃ c, c ∉ l
  two : ∀ a : K, a + a = 0 → a = 0
open Scalar
variable {K I J V : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem alz (a : K) : 0+a = a := (acm ..).trans (arz _)
theorem ali (a : K) : -a+a = 0 := (acm ..).trans (ari _)
theorem mlz (a : K) : 0*a = 0 := (mcm ..).trans (mrz _)
theorem mlo (a : K) : 1*a = a := (mcm ..).trans (mro _)
theorem mac (a b c : K) : (a+b)*c = a*c+b*c := by
  rw [mcm, mad, mcm c a, mcm c b]
theorem exchange (a b c d : K) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [aas, ← aas b c, acm b c, aas c b, aas a c]
theorem add_cancel (a b c : K) (h : a+b = a+c) : b = c := by
  have e := congrArg (fun x => -a + x) h
  change -a + (a+b) = -a + (a+c) at e
  rw [← aas, ali, alz, ← aas, ali, alz] at e
  exact e
theorem zero_of_sum (a b : K) (h : a+b = 0) : b = -a :=
  add_cancel a b (-a) (h.trans (ari a).symm)
theorem nz : -(0 : K) = 0 := by
  have h := ari (0 : K)
  rw [alz] at h
  exact h
theorem nn (a : K) : -(-a) = a := (zero_of_sum (-a) a (ali a)).symm
theorem nadd (a b : K) : -(a+b) = -a + -b := by
  symm
  apply zero_of_sum
  rw [exchange, ari, ari, arz]
theorem mnr (a b : K) : a * -b = -(a*b) := by
  apply zero_of_sum
  rw [← mad, ari, mrz]
theorem mnl (a b : K) : -a * b = -(a*b) := by
  rw [mcm, mnr, mcm]
theorem mul_swap (a b c : K) : a * (b*c) = b * (a*c) := by
  rw [← mas, mcm a b, mas]
theorem mul_cancel (a b c : K) (hc : c ≠ 0) (h : a*c = b*c) : a = b := by
  obtain ⟨d,hd⟩ := solve c 1 hc
  have e := congrArg (fun x => x*d) h
  change a*c*d = b*c*d at e
  rw [mas, mas, mcm c d, hd, mro, mro] at e
  exact e
theorem adjust (a b t : K) (hb : b ≠ 0) : ∃ c, a+c*b=t := by
  obtain ⟨c,hc⟩ := solve b (-a+t) hb
  exact ⟨c,by rw [hc, ← aas, ari, alz]⟩
def total (l : List I) (f : I → K) : K :=
  match l with
  | [] => 0
  | i :: l => f i + total l f
omit [One K] [Neg K] [Mul K] [Scalar K] in
theorem total_eq (l : List I) {f g : I → K}
    (h : ∀ i, i ∈ l → f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, total, h i (by simp), ih (fun j hj => h j (List.Mem.tail _ hj))]
theorem total_zero (l : List I) (f : I → K) (h : ∀ i, i ∈ l → f i = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, h i (by simp), ih (fun j hj => h j (List.Mem.tail _ hj)), arz]
theorem total_add (l : List I) (f g : I → K) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => exact (arz _).symm
  | cons i l ih => rw [total, total, total, ih, exchange]
theorem total_neg (l : List I) (f : I → K) :
    total l (fun i => - f i) = - total l f := by
  induction l with
  | nil => exact nz.symm
  | cons i l ih => rw [total, total, ih, nadd]
theorem total_mul (l : List I) (c : K) (f : I → K) :
    total l (fun i => c*f i) = c * total l f := by
  induction l with
  | nil => exact (mrz _).symm
  | cons i l ih => rw [total, total, ih, mad]
theorem total_mulr (l : List I) (f : I → K) (c : K) :
    total l (fun i => f i*c) = total l f*c := by
  induction l with
  | nil => exact (mlz _).symm
  | cons i l ih => rw [total, total, ih, mac]
theorem total_swap (l : List I) (m : List J) (f : I → J → K) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => exact (total_zero m _ (fun _ _ => rfl)).symm
  | cons i l ih =>
    change total m (f i) + total l (fun k => total m (f k)) =
      total m (fun j => f i j + total l (fun k => f k j))
    rw [total_add, ih]
omit [One K] [Neg K] [Mul K] [Scalar K] in
theorem total_map (l : List I) (u : I → J) (f : J → K) :
    total (l.map u) f = total l (fun i => f (u i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, total, total, ih]
theorem total_single (l : List I) (nd : l.Nodup) (f : I → K)
    (y : I) (hy : y ∈ l) (h : ∀ i, i ∈ l → i ≠ y → f i = 0) :
    total l f = f y := by
  induction l with
  | nil => simp at hy
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hy with e|e
    · subst i
      rw [total, total_zero l f (by
        intro j hj
        exact h j (List.Mem.tail _ hj) (by intro eq; exact ni (eq ▸ hj))), arz]
    · have ne : i ≠ y := by intro eq; exact ni (eq ▸ e)
      rw [total, h i (by simp) ne, alz, ih nd e (fun j hj => h j (List.Mem.tail _ hj))]
theorem nd_filter (l : List I) (p : I → Bool) (nd : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    by_cases e : p i = true
    · rw [List.filter_cons_of_pos e]
      exact List.nodup_cons.mpr ⟨fun h => hi (List.mem_filter.mp h).1, ih nd⟩
    · rw [List.filter_cons_of_neg e]
      exact ih nd
theorem total_filter (l : List I) (p : I → Bool) (f : I → K) :
    total (l.filter p) f = total l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases e : p i = true
    · rw [List.filter_cons_of_pos e, total, total, ih, if_pos e]
    · rw [List.filter_cons_of_neg e, total, ih, if_neg e, alz]
def Linear (op : V → K → V → V) (f : V → K) : Prop :=
  ∀ x c y, f (op x c y) = f x + c*f y
theorem linear_sum {op : V → K → V → V} {f g : V → K}
    (hf : Linear op f) (hg : Linear op g) (t : K) :
    Linear op (fun x => f x + t * g x) := by
  intro x c y
  dsimp only
  rw [hf, hg, mad, mul_swap t c, mad c, exchange]
theorem represent (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup)
    (g : V → K) (hg : Linear op g)
    (vanish : ∀ x, (∀ i, i ∈ l → f i x = 0) → g x = 0) :
    ∃ a : I → K, ∀ x, g x = total l (fun i => a i * f i x) := by
  classical
  induction l generalizing g with
  | nil => exact ⟨fun _ => 0, fun x => vanish x (by simp)⟩
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have recstep : ∃ c : K, ∀ x, (∀ j, j ∈ l → f j x = 0) → g x + c*f i x = 0 := by
      by_cases h : ∃ u, (∀ j, j ∈ l → f j u = 0) ∧ f i u ≠ 0
      · obtain ⟨u,hu,nu⟩ := h
        obtain ⟨c,hc⟩ := adjust (g u) (f i u) 0 nu
        refine ⟨c,?_⟩
        intro x hx
        obtain ⟨d,hd⟩ := adjust (f i x) (f i u) 0 nu
        have eq : ∀ j, j ∈ i::l → f j (op x d u) = 0 := by
          intro j hj
          rw [hf j]
          rcases List.mem_cons.mp hj with h|h
          · subst j; exact hd
          · rw [hx j h, hu j h, mrz, arz]
        have g0 := vanish _ eq
        have ha := linear_sum hg (hf i) c x d u
        change g (op x d u) + c*f i (op x d u) =
          g x + c*f i x + d*(g u + c*f i u) at ha
        rw [g0, eq i (by simp), mrz, arz, hc, mrz, arz] at ha
        exact ha.symm
      · refine ⟨0,?_⟩
        intro x hx
        have h0 : f i x = 0 := Classical.byContradiction (fun he => h ⟨x,hx,he⟩)
        rw [mlz, arz]
        apply vanish
        intro j hj
        rcases List.mem_cons.mp hj with e|e
        · subst j; exact h0
        · exact hx j e
    obtain ⟨c,hc⟩ := recstep
    obtain ⟨a,ha⟩ := ih nd _ (linear_sum hg (hf i) c) hc
    let b := fun j => if j = i then -c else a j
    refine ⟨b,?_⟩
    intro x
    have htail : total l (fun j => b j * f j x) = total l (fun j => a j * f j x) := by
      apply total_eq
      intro j hj
      have ne : j ≠ i := by intro he; exact ni (he ▸ hj)
      unfold b
      rw [if_neg ne]
    rw [total, htail, ← ha x]
    have head : b i = -c := if_pos rfl
    rw [head, mnl, acm (g x), ← aas, ali, alz]
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
abbrev Mat (I K : Type) := I → I → K
def GraphSym (X : Mat I K) := ∀ i j, X i j = X j i
def Skew (X : Mat I K) := ∀ i j, X i j = -(X j i)
def Pat (G : I → I → Prop) (X : Mat I K) :=
  (∀ i, X i i = 0) ∧ (∀ i j, G i j → X i j = 0)
def mm (l : List I) (X Y : Mat I K) : Mat I K :=
  fun i j => total l (fun k => X i k * Y k j)
def mv (l : List I) (X : Mat I K) (i : I) (x : I → K) :=
  total l (fun j => X i j * x j)
def mpow [DecidableEq I] (l : List I) (X : Mat I K) : Nat → Mat I K
  | 0 => fun i j => if i = j then 1 else 0
  | k+1 => mm l X (mpow l X k)
def spow (r : K) : Nat → K
  | 0 => 1
  | k+1 => r * spow r k
def trm (l : List I) (X Y : Mat I K) : K := total l (fun i => mm l X Y i i)
def Comm (l : List I) (X Y : Mat I K) : Prop :=
  ∀ i j, mm l X Y i j = mm l Y X i j
def TraceTest [DecidableEq I] (l : List I) (X Y : Mat I K) : Prop :=
  ∀ k, k < l.length → trm l Y (mpow l X k) = 0
def RelativeSMP [DecidableEq I] (l : List I) (G : I → I → Prop) (X : Mat I K) : Prop :=
  ∀ Y : Mat I K, GraphSym Y → Pat G Y → Comm l X Y → TraceTest l X Y → ∀ i j, Y i j = 0
def Eigen (l : List I) (A : Mat I K) (r : K) (z : I → K) : Prop :=
  ∀ i, mv l A i z = r*z i
def Visible (l : List I) (A : Mat I K) (r : K) (T : I → Prop) : Prop :=
  ∀ z, Eigen l A r z → (∃ i, z i ≠ 0) →
    ∃ i j, T i ∧ T j ∧ i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
def lift (l : List I) : List (Option I) := none :: l.map some
def extended (G : I → I → Prop) (T : I → Prop) : Option I → Option I → Prop
  | none, none => False
  | some i, none => T i
  | none, some j => T j
  | some i, some j => G i j
def D (A : Mat I K) (r : K) : Mat (Option I) K
  | none, none => r
  | some _, none => 0
  | none, some _ => 0
  | some i, some j => A i j
def old (Y : Mat (Option I) K) : Mat I K := fun i j => Y (some i) (some j)
def column (Y : Mat (Option I) K) : I → K := fun i => Y (some i) none
omit [One K] [Neg K] [Mul K] [Scalar K] in
theorem split_total (l : List I) (f : Option I → K) :
    total (lift l) f = f none + total l (fun i => f (some i)) := by
  rw [lift, total, total_map]
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
theorem sym_D (A : Mat I K) (ha : GraphSym A) (r : K) : GraphSym (D A r) := by
  intro i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · exact ha _ _
theorem old_left (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i j : I) :
    mm (lift l) (D A r) Y (some i) (some j) = mm l A (old Y) i j := by
  unfold mm
  rw [split_total]
  change 0*Y none (some j) + _ = _
  rw [mlz, alz]
  rfl
theorem old_right (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i j : I) :
    mm (lift l) Y (D A r) (some i) (some j) = mm l (old Y) A i j := by
  unfold mm
  rw [split_total]
  change Y (some i) none * 0 + _ = _
  rw [mrz, alz]
  rfl
theorem col_left (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i : I) :
    mm (lift l) (D A r) Y (some i) none = mv l A i (column Y) := by
  unfold mm
  rw [split_total]
  change 0 * Y none none + _ = _
  rw [mlz, alz]
  rfl
theorem col_right (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i : I) :
    mm (lift l) Y (D A r) (some i) none = r * column Y i := by
  unfold mm
  rw [split_total]
  change Y (some i) none * r + total l (fun k => Y (some i) (some k) * 0) = _
  rw [total_zero l _ (fun _ _ => mrz _), arz, mcm]
  rfl
theorem diagonal_right (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) :
    mm (lift l) Y (D A r) none none = Y none none * r := by
  unfold mm
  rw [split_total]
  change Y none none * r + total l (fun k => Y none (some k) * 0) = _
  rw [total_zero l _ (fun _ _ => mrz _), arz]
theorem mm_D (l : List I) (A B : Mat I K) (r s : K) :
    mm (lift l) (D A r) (D B s) = D (mm l A B) (r*s) := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => exact diagonal_right l B s (D A r)
    | some j =>
      unfold mm
      rw [split_total]
      change r * 0 + total l (fun k => 0 * B k j) = 0
      rw [mrz, total_zero l _ (fun _ _ => mlz _), arz]
  | some i =>
    cases j with
    | none =>
      rw [col_right]
      exact mrz _
    | some j => exact old_left l A r (D B s) i j
variable [DecidableEq I]
theorem pow_D (l : List I) (A : Mat I K) (r : K) (k : Nat) :
    mpow (lift l) (D A r) k = D (mpow l A k) (spow r k) := by
  induction k with
  | zero =>
    funext i j
    cases i <;> cases j <;> simp [mpow,D,spow]
  | succ k ih => rw [mpow, ih, mm_D, mpow, spow]
theorem trace_old (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K)
    (hy : Y none none = 0) (k : Nat) :
    trm (lift l) Y (mpow (lift l) (D A r) k) = trm l (old Y) (mpow l A k) := by
  rw [pow_D]
  unfold trm
  rw [split_total, diagonal_right, hy, mlz, alz]
  exact total_eq l (fun i _ => old_right l _ _ Y i i)
omit [DecidableEq I] [One K] [Neg K] [Scalar K] in
theorem kernel_visible (l : List I) (A : Mat I K) (r : K) (T : I → Prop)
    (hv : Visible l A r T) (z : I → K) (hz : Eigen l A r z)
    (ht : ∀ i, T i → z i = 0) (i : I) : z i = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,_,tu,_,_,nu,_⟩ := hv z hz ⟨i,h⟩
  exact nu (ht u tu)
theorem block_witness (l : List I) (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : RelativeSMP l G A) (hv : Visible l A r T) :
    RelativeSMP (lift l) (extended G T) (D A r) := by
  intro Y sy py cy ty
  have sx : GraphSym (old Y) := fun i j => sy (some i) (some j)
  have px : Pat G (old Y) :=
    ⟨fun i => py.1 (some i), fun i j e => py.2 (some i) (some j) e⟩
  have cx : Comm l A (old Y) := by
    intro i j
    have h := cy (some i) (some j)
    rw [old_left, old_right] at h
    exact h
  have tx : TraceTest l A (old Y) := by
    intro k hk
    have hk' : k < (lift l).length := by simp [lift]; omega
    exact (trace_old l A r Y (py.1 none) k).symm.trans (ty k hk')
  have ex : Eigen l A r (column Y) := by
    intro i
    have h := cy (some i) none
    rw [col_left, col_right] at h
    exact h
  have cz := kernel_visible l A r T hv (column Y) ex (fun i hi => py.2 (some i) none hi)
  have ox := ha (old Y) sx px cx tx
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact py.1 none
    | some j => exact (sy none (some j)).trans (cz j)
  | some i =>
    cases j with
    | none => exact cz i
    | some j => exact ox i j
end Augment
end
section
namespace NG.Release
open Augment NG.Local
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I] [DecidableEq J]
def off (G : J → J → Prop) (X : Mat J K) :=
  ∀ i j, i ≠ j → ¬ G i j → X i j = 0
def exactGraph (G : J → J → Prop) (X : Mat J K) :=
  GraphSym X ∧ ∀ i j, i ≠ j → (X i j ≠ 0 ↔ G i j)
def cut (T : I → Prop) (y : I) : I → Prop := fun i => T i ∧ i ≠ y
def safe (l : List I) (G : I → I → Prop) (T : I → Prop)
    (X : Mat (Option I) K) :=
  RelativeSMP (lift l) (extended G T) X ∧
  ∀ y, T y → RelativeSMP (lift l) (extended G (cut T y)) X
theorem block_cut (l : List I) (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : RelativeSMP l G A)
    (hv : Visible l A r T) (y : I) :
    RelativeSMP (lift l) (extended G (cut T y)) (D A r) := by
  intro Y sy py cy ty
  have sx : GraphSym (old Y) := fun i j => sy (some i) (some j)
  have px : Pat G (old Y) :=
    ⟨fun i => py.1 (some i), fun i j e => py.2 (some i) (some j) e⟩
  have cx : Comm l A (old Y) := by
    intro i j
    have h := cy (some i) (some j)
    rw [old_left, old_right] at h
    exact h
  have tx : TraceTest l A (old Y) := by
    intro k hk
    have hk' : k < (lift l).length := by simp [lift]; omega
    exact (trace_old l A r Y (py.1 none) k).symm.trans (ty k hk')
  have ex : Eigen l A r (column Y) := by
    intro i
    have h := cy (some i) none
    rw [col_left, col_right] at h
    exact h
  have cz : ∀ i, column Y i = 0 := by
    intro i
    apply Classical.byContradiction
    intro h
    obtain ⟨u, v, tu, tv, ne, nu, nv⟩ := hv _ ex ⟨i, h⟩
    by_cases hu : u = y
    · exact nv (py.2 (some v) none (show cut T y v from ⟨tv,fun h => ne (hu.trans h.symm)⟩))
    · exact nu (py.2 (some u) none (show cut T y u from ⟨tu,hu⟩))
  have ox := ha (old Y) sx px cx tx
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact py.1 none
    | some j => exact (sy none (some j)).trans (cz j)
  | some i =>
    cases j with
    | none => exact cz i
    | some j => exact ox i j
theorem startSafe (l : List I) (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : RelativeSMP l G A) (hv : Visible l A r T) :
    safe l G T (D A r) :=
  ⟨block_witness l G A r T ha hv, fun y _ => block_cut l G A r T ha hv y⟩
def carries (G : I → I → Prop) (T : I → Prop) (X : Mat (Option I) K) :=
  GraphSym X ∧ off (extended G T) X ∧ ∀ i j, i ≠ j → G i j → X (some i) (some j) ≠ 0
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [DecidableEq I] in
theorem startGraph (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : exactGraph G A) :
    carries G T (D A r) := by
  refine ⟨?_, ?_, fun i j h a => (ha.2 i j h).mpr a⟩
  · intro i j
    cases i <;> cases j <;> first | rfl | exact ha.1 _ _
  · intro i j ne ng
    cases i with
    | none =>
      cases j
      · exact False.elim (ne rfl)
      · rfl
    | some i =>
      cases j with
      | none => rfl
      | some j =>
        apply Classical.byContradiction
        intro h
        exact ng ((ha.2 i j (fun e => ne (congrArg some e))).mp h)
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [DecidableEq I] in
theorem off_cut (G : I → I → Prop) (T : I → Prop) (y : I)
    (X : Mat (Option I) K) (h : carries G T X) (zero : X (some y) none = 0) :
    off (extended G (cut T y)) X := by
  intro i j ne hmissing
  by_cases hq : extended G T i j
  · cases i with
    | none =>
      cases j with
      | none => exact False.elim (ne rfl)
      | some j =>
        have hj : j = y := Classical.byContradiction fun no =>
          hmissing (show cut T y j from ⟨hq, no⟩)
        rw [h.1, hj, zero]
    | some i =>
      cases j with
      | none =>
        have hi : i = y := Classical.byContradiction fun no =>
          hmissing (show cut T y i from ⟨hq, no⟩)
        rw [hi, zero]
      | some j => exact False.elim (hmissing hq)
  · exact h.2.1 i j ne hq
def keep (l : List I) (G : I → I → Prop) (T : I → Prop)
    (X B : Mat (Option I) K) :=
  safe l G T B ∧ ∀ i j, X i j ≠ 0 → B i j ≠ 0
def LocalStep (l : List I) (G : I → I → Prop) (T : I → Prop)
    (d : Mat (Option I) K → Nat) :=
  ∀ X y, T y → carries G T X → safe l G T X →
    off (extended G (cut T y)) X →
    RelativeSMP (lift l) (extended G (cut T y)) X →
    ∃ B, keep l G T X B ∧ GraphSym B ∧ off (extended G T) B ∧
      B (some y) none ≠ 0 ∧ d B ≤ d X
theorem fill (l : List I) (G : I → I → Prop) (T : I → Prop)
    (d : Mat (Option I) K → Nat) (hs : LocalStep l G T d)
    (X : Mat (Option I) K) (hc : carries G T X) (hx : safe l G T X)
    (s : List I) :
    ∃ B, carries G T B ∧ safe l G T B ∧ d B ≤ d X ∧
      ∀ i, i ∈ s → T i → B (some i) none ≠ 0 := by
  induction s with
  | nil => exact ⟨X, hc, hx, Nat.le_refl _, fun i hi => False.elim (by simp at hi)⟩
  | cons y s ih =>
    obtain ⟨M, hm, hms, hle, prev⟩ := ih
    by_cases h : T y ∧ M (some y) none = 0
    · obtain ⟨B, ⟨hb, kn⟩, sym, nf, onY, le⟩ :=
        hs M y h.1 hm hms (off_cut G T y M hm h.2) (hms.2 y h.1)
      refine ⟨B, ⟨sym, nf, fun i j a b => kn _ _ (hm.2.2 i j a b)⟩, hb,
        Nat.le_trans le hle, ?_⟩
      intro i hi ti
      rcases List.mem_cons.mp hi with he|he
      · subst i; exact onY
      · exact kn _ _ (prev i he ti)
    · refine ⟨M, hm, hms, hle, ?_⟩
      intro i hi ti
      rcases List.mem_cons.mp hi with he|he
      · subst i; exact fun z => h ⟨ti,z⟩
      · exact prev i he ti
theorem augment (l : List I) (covers : ∀ i, i ∈ l) (G : I → I → Prop)
    (T : I → Prop) (d : Mat (Option I) K → Nat) (hs : LocalStep l G T d)
    (A : Mat I K) (r : K) (ha : exactGraph G A) (hsmp : RelativeSMP l G A)
    (hv : Visible l A r T) :
    ∃ B, exactGraph (extended G T) B ∧ RelativeSMP (lift l) (extended G T) B ∧
      d B ≤ d (D A r) := by
  obtain ⟨B, hc, safeB, le, onT⟩ :=
    fill l G T d hs _ (startGraph G A r T ha) (startSafe l G A r T hsmp hv) l
  refine ⟨B, ⟨hc.1, ?_⟩, safeB.1, le⟩
  intro i j ne
  constructor
  · intro nz
    exact Classical.byContradiction fun h => nz (hc.2.1 i j ne h)
  · intro adj
    cases i with
    | none =>
      cases j with
      | none => exact False.elim adj
      | some j => rw [hc.1]; exact onT j (covers j) adj
    | some i =>
      cases j with
      | none => exact onT i (covers i) adj
      | some j =>
        exact hc.2.2 i j (fun e => ne (congrArg some e)) adj
end NG.Release
end
section
namespace SMPProjection
variable {K V : Type} [Zero K] [Zero V] [Mul K] [Div K] [Sub K] [Sub V]
structure Space (K V : Type) [Zero K] [Zero V] [Mul K] [Div K] [Sub K] [Sub V] where
  dot : V → V → K
  sm : K → V → V
  symm : ∀ x y : V, dot x y = dot y x
  zero : ∀ x : V, dot x 0 = 0
  definite : ∀ x : V, x ≠ 0 → dot x x ≠ 0
  axpy : ∀ (u x y : V) (c : K), dot u (x - sm c y) = dot u x - c * dot u y
  scale : ∀ (u v : V) (c : K), dot (sm c u) v = c * dot u v
  subSelf : ∀ a : K, a - a = 0
  subZero : ∀ a : K, a - 0 = a
  mulZero : ∀ a : K, a * 0 = 0
  zeroMul : ∀ a : K, 0 * a = 0
  divMul : ∀ a b : K, b ≠ 0 → a / b * b = a
  zeroDiv : ∀ a : K, 0 / a = 0
  cancelRight : ∀ a b c : K, c ≠ 0 → a * c = b * c → a = b
variable (S : Space K V)
def Sep (e : Nat → V) (m : Nat) (x : V) : Prop :=
  (∀ j, j < m → S.dot (e j) x = 0) → x = 0
def Dual (x u : Nat → V) (q : Nat) : Prop :=
  (∀ i, i < q → S.dot (u i) (x i) ≠ 0) ∧
  (∀ i, i < q → ∀ j, j < q → i ≠ j → S.dot (u i) (x j) = 0)
def skip (p i : Nat) : Nat := if i < p then i else i+1
theorem skip_ne (p i : Nat) : skip p i ≠ p := by
  unfold skip
  split <;> omega
theorem skip_le (p i : Nat) : skip p i ≤ i+1 := by
  unfold skip
  split <;> omega
theorem skip_inj (p i j : Nat) (h : i ≠ j) : skip p i ≠ skip p j := by
  unfold skip
  split <;> split <;> omega
theorem dimension (e : Nat → V) (m : Nat) (basis : ∀ x, Sep S e m x)
    (d q : Nat) (x u : Nat → V)
    (hx : Dual S x u q)
    (hz : ∀ i, i < q → ∀ j, d ≤ j → j < m → S.dot (e j) (x i) = 0) :
    q ≤ d := by
  induction d generalizing q x u with
  | zero =>
    by_cases h : 0 < q
    · have h0 : x 0 = 0 := basis _ (fun j hj => hz 0 h j (Nat.zero_le j) hj)
      have hn := hx.1 0 h
      rw [h0, S.zero] at hn
      exact False.elim (hn rfl)
    · omega
  | succ d ih =>
    by_cases h : ∃ p, p < q ∧ S.dot (e d) (x p) ≠ 0
    · obtain ⟨p,hp,hpiv⟩ := h
      let f (i : Nat) := skip p i
      have hf (i : Nat) (hi : i < q-1) : f i < q := by
        have a := skip_le p i
        unfold f
        omega
      let c (i : Nat) := S.dot (e d) (x (f i)) / S.dot (e d) (x p)
      let y (i : Nat) := x (f i) - S.sm (c i) (x p)
      let w (i : Nat) := u (f i)
      have he (i j : Nat) (hi : i < q-1) :
          S.dot (w i) (y j) = S.dot (u (f i)) (x (f j)) := by
        have hp0 : S.dot (u (f i)) (x p) = 0 :=
          hx.2 _ (hf i hi) _ hp (skip_ne p i)
        unfold w y
        rw [S.axpy, hp0, S.mulZero, S.subZero]
      have hd : Dual S y w (q-1) := by
        constructor
        · intro i hi
          rw [he i i hi]
          exact hx.1 _ (hf i hi)
        · intro i hi j hj hij
          rw [he i j hi]
          exact hx.2 _ (hf i hi) _ (hf j hj) (skip_inj p i j hij)
      have hz' : ∀ i, i < q-1 → ∀ j, d ≤ j → j < m → S.dot (e j) (y i) = 0 := by
        intro i hi j hj hjm
        unfold y
        rw [S.axpy]
        by_cases hje : j = d
        · subst j
          unfold c
          rw [S.divMul _ _ hpiv, S.subSelf]
        · rw [hz _ (hf i hi) _ (by omega) hjm, hz _ hp _ (by omega) hjm,
            S.mulZero, S.subSelf]
      have hle := ih (q-1) y w hd hz'
      omega
    · have hz' : ∀ i, i < q → ∀ j, d ≤ j → j < m → S.dot (e j) (x i) = 0 := by
        intro i hi j hj hjm
        by_cases hje : j = d
        · subst j
          exact Classical.byContradiction (fun he => h ⟨i,hi,he⟩)
        · exact hz _ hi _ (by omega) hjm
      have hle := ih q x u hx hz'
      omega
def strip (v : Nat → V) (y : V) : Nat → V
  | 0 => y
  | k+1 => strip v y k - S.sm (S.dot (v k) y / S.dot (v k) (v k)) (v k)
theorem pairing (v : Nat → V) (z y : V) (k : Nat)
    (h : ∀ i, i < k → S.dot z (v i) = 0 ∨ S.dot (v i) y = 0) :
    S.dot z (strip S v y k) = S.dot z y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [strip, S.axpy, ih (fun i hi => h i (by omega))]
    rcases h k (by omega) with h0|h0
    · rw [h0, S.mulZero, S.subZero]
    · rw [h0, S.zeroDiv, S.zeroMul, S.subZero]
theorem perpendicular (v : Nat → V) (q : Nat) (ho : Dual S v v q)
    (y : V) (k : Nat) (hk : k ≤ q) (i : Nat) (hi : i < k) :
    S.dot (v i) (strip S v y k) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [strip, S.axpy]
    by_cases he : i = k
    · subst i
      have h : S.dot (v k) (strip S v y k) = S.dot (v k) y :=
        pairing S v (v k) y k (fun j hj => Or.inl (ho.2 k (by omega) j (by omega) (by omega)))
      rw [h, S.divMul _ _ (ho.1 k (by omega)), S.subSelf]
    · rw [ho.2 i (by omega) k (by omega) he, S.mulZero, S.subZero]
      exact ih (by omega) (by omega)
def Sparse (e : Nat → V) (T : Nat → Prop) (x : V) : Prop :=
  ∀ a b, T a → T b → a ≠ b → S.dot (e a) x = 0 ∨ S.dot (e b) x = 0
def Nonisolated (A : V → V) (e : Nat → V) (T : Nat → Prop) (y : Nat) : Prop :=
  T y ∧ ∃ z, T z ∧ z ≠ y ∧ S.dot (A (e z)) (e y) ≠ 0
theorem projection_bound (e : Nat → V) (m : Nat) (basis : ∀ x, Sep S e m x)
    (T : Nat → Prop) (orth : ∀ a b, T a → T b → a ≠ b → S.dot (e a) (e b) = 0)
    (A : V → V) (symA : ∀ x y, S.dot (A x) y = S.dot x (A y))
    (q : Nat) (ev : Nat → K) (distinct : ∀ i, i < q → ∀ j, j < q → i ≠ j → ev i ≠ ev j)
    (v : Nat → V) (nz : ∀ i, i < q → v i ≠ 0)
    (eig : ∀ i, i < q → A (v i) = S.sm (ev i) (v i))
    (sparse : ∀ i, i < q → Sparse S e T (v i))
    (r : Nat) (ys : Nat → Nat) (hy : ∀ j, j < r → Nonisolated S A e T (ys j))
    (inj : ∀ i, i < r → ∀ j, j < r → i ≠ j → ys i ≠ ys j) :
    q+r ≤ m := by
  have ho : Dual S v v q := by
    constructor
    · exact fun i hi => S.definite _ (nz i hi)
    · intro i hi j hj hne
      have h := symA (v i) (v j)
      rw [eig i hi, eig j hj, S.scale, S.symm (v i) (S.sm _ _), S.scale,
          S.symm (v j) (v i)] at h
      exact Classical.byContradiction (fun h0 => distinct _ hi _ hj hne
        (S.cancelRight _ _ _ h0 h))
  let w (j : Nat) := strip S v (e (ys j)) q
  have hvw : ∀ i, i < q → ∀ j, S.dot (v i) (w j) = 0 :=
    fun i hi j => perpendicular S v q ho (e (ys j)) q (Nat.le_refl _) _ hi
  have hwn (j : Nat) (hj : j < r) : w j ≠ 0 := by
    obtain ⟨hjT,z,hzT,hne,hedge⟩ := hy j hj
    have hp : S.dot (A (e z)) (w j) = S.dot (A (e z)) (e (ys j)) := by
      apply pairing
      intro i hi
      rcases sparse i hi z (ys j) hzT hjT hne with h|h
      · left
        rw [symA, eig i hi, S.symm, S.scale, S.symm, h, S.mulZero]
      · right
        rw [S.symm, h]
    intro h0
    rw [h0, S.zero] at hp
    exact hedge hp.symm
  have hww (i : Nat) (hi : i < r) (j : Nat) (hj : j < r) (hne : i ≠ j) :
      S.dot (w i) (w j) = 0 := by
    have h1 : S.dot (w i) (w j) = S.dot (w i) (e (ys j)) := by
      apply pairing
      intro k hk
      exact Or.inl ((S.symm _ _).trans (hvw k hk i))
    rw [h1, S.symm]
    have h2 : S.dot (e (ys j)) (w i) = S.dot (e (ys j)) (e (ys i)) := by
      apply pairing
      intro k hk
      rcases sparse k hk (ys j) (ys i) (hy j hj).1 (hy i hi).1
          (Ne.symm (inj _ hi _ hj hne)) with h|h
      · exact Or.inl h
      · exact Or.inr ((S.symm _ _).trans h)
    exact h2.trans (orth _ _ (hy j hj).1 (hy i hi).1 (Ne.symm (inj _ hi _ hj hne)))
  let f (i : Nat) := if i < q then v i else w (i-q)
  have hf : Dual S f f (q+r) := by
    constructor
    · intro i hi
      apply S.definite
      unfold f
      split
      · exact nz _ (by omega)
      · exact hwn _ (by omega)
    · intro i hi j hj hne
      unfold f
      split <;> split
      · exact ho.2 _ (by omega) _ (by omega) hne
      · exact hvw _ (by omega) _
      · exact (S.symm _ _).trans (hvw _ (by omega) _)
      · exact hww _ (by omega) _ (by omega) (by omega)
  exact dimension S e m basis m (q+r) f f hf (by intro i hi j hj hj'; omega)
theorem augmentation_candidate (e : Nat → V) (m : Nat) (basis : ∀ x, Sep S e m x)
    (T : Nat → Prop) (orth : ∀ a b, T a → T b → a ≠ b → S.dot (e a) (e b) = 0)
    (A : V → V) (symA : ∀ x y, S.dot (A x) y = S.dot x (A y))
    (q : Nat) (ev : Nat → K) (distinct : ∀ i, i < q → ∀ j, j < q → i ≠ j → ev i ≠ ev j)
    (existsEig : ∀ i, i < q → ∃ x, x ≠ 0 ∧ A x = S.sm (ev i) x)
    (r : Nat) (ys : Nat → Nat) (hy : ∀ j, j < r → Nonisolated S A e T (ys j))
    (inj : ∀ i, i < r → ∀ j, j < r → i ≠ j → ys i ≠ ys j)
    (large : m < q+r) :
    ∃ i, i < q ∧ (∃ x, x ≠ 0 ∧ A x = S.sm (ev i) x) ∧
      ∀ x, x ≠ 0 → A x = S.sm (ev i) x →
        ∃ a b, T a ∧ T b ∧ a ≠ b ∧ S.dot (e a) x ≠ 0 ∧ S.dot (e b) x ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro fail
  have chooseVec (i : Nat) : ∃ x, i < q →
      x ≠ 0 ∧ A x = S.sm (ev i) x ∧ Sparse S e T x := by
    by_cases hi : i < q
    · have h : ∃ x, x ≠ 0 ∧ A x = S.sm (ev i) x ∧ Sparse S e T x := by
        apply Classical.byContradiction
        intro none
        apply fail
        refine ⟨i,hi,existsEig i hi,?_⟩
        intro x hx he
        apply Classical.byContradiction
        intro bad
        apply none
        refine ⟨x,hx,he,?_⟩
        intro a b ha hb hne
        by_cases h : S.dot (e a) x = 0
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction (fun h' => bad ⟨a,b,ha,hb,hne,h,h'⟩))
      obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  let v (i : Nat) := Classical.choose (chooseVec i)
  have spec (i : Nat) (hi : i < q) :
      v i ≠ 0 ∧ A (v i) = S.sm (ev i) (v i) ∧ Sparse S e T (v i) :=
    Classical.choose_spec (chooseVec i) hi
  have h := projection_bound S e m basis T orth A symA q ev distinct v
    (fun i hi => (spec i hi).1) (fun i hi => (spec i hi).2.1)
    (fun i hi => (spec i hi).2.2) r ys hy inj
  omega
end SMPProjection
end
section
noncomputable section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
private def quotField (a b : K) : K := by
  classical
  exact if hb : b ≠ 0 then Classical.choose (solve b a hb) else 0
private theorem quot_mul (a b : K) (hb : b ≠ 0) : quotField a b * b = a := by
  unfold quotField
  rw [dif_pos hb]
  exact Classical.choose_spec (solve b a hb)
private theorem zero_quot (b : K) : quotField 0 b = 0 := by
  by_cases hb : b ≠ 0
  · apply mul_cancel _ _ b hb
    rw [quot_mul _ _ hb, mlz]
  · unfold quotField
    rw [dif_neg hb]
local instance projDiv : Div K := ⟨quotField⟩
local instance projSub : Sub K := ⟨fun a b => a + -b⟩
local instance projZeroVec : Zero (I → K) := ⟨fun _ => 0⟩
local instance projSubVec : Sub (I → K) := ⟨fun a b i => a i + -(b i)⟩
private def pairingRows (l : List I) (x y : I → K) :=
  total l (fun i => x i * y i)
private def action (l : List I) (A : Mat I K) (x : I → K) : I → K :=
  fun i => mv l A i x
private theorem dotAxpy (l : List I) (u x y : I → K) (c : K) :
    pairingRows l u (fun i => x i + -(c * y i)) =
      pairingRows l u x + -(c * pairingRows l u y) := by
  unfold pairingRows
  rw [← total_mul, ← total_neg, ← total_add]
  apply total_eq
  intro i _
  rw [mad, mnr, mul_swap (u i) c]
private theorem dotScale (l : List I) (u v : I → K) (c : K) :
    pairingRows l (fun i => c * u i) v = c * pairingRows l u v := by
  unfold pairingRows
  rw [← total_mul]
  exact total_eq l (fun _ _ => mas _ _ _)
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
private theorem nzCoord {x : I → K} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  apply hx
  funext i
  exact Classical.byContradiction (fun h => bad ⟨i, h⟩)
private def rowsSpace (l : List I)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i * x i) ≠ 0) :
    SMPProjection.Space K (I → K) where
  dot := pairingRows l
  sm := fun c x i => c * x i
  symm := fun _ _ => total_eq l (fun _ _ => mcm _ _)
  zero := fun _ => total_zero l _ (fun _ _ => mrz _)
  definite := fun x hx => positive x (nzCoord hx)
  axpy := dotAxpy l
  scale := dotScale l
  subSelf := ari
  subZero := fun a => by change a + -(0 : K) = a; rw [nz, arz]
  mulZero := mrz
  zeroMul := mlz
  divMul := quot_mul
  zeroDiv := zero_quot
  cancelRight := mul_cancel
private theorem symAction (l : List I) (A : Mat I K) (sym : GraphSym A) (x y : I → K) :
    pairingRows l (action l A x) y = pairingRows l x (action l A y) := by
  calc
    _ = total l (fun i => total l (fun j => (A i j * x j) * y i)) := by
      exact total_eq l (fun i _ => (total_mulr l (fun j => A i j * x j) (y i)).symm)
    _ = total l (fun j => total l (fun i => (A i j * x j) * y i)) :=
      total_swap l l (fun i j => (A i j * x j) * y i)
    _ = _ := by
      unfold pairingRows action mv
      apply total_eq
      intro j _
      rw [← total_mul]
      apply total_eq
      intro i _
      rw [sym i j, mcm (A j i) (x j), mas]
section Coordinates
variable [DecidableEq I]
private def coord (a : I) : I → K := fun i => if i = a then 1 else 0
private theorem leftCoord (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (a : I) (x : I → K) : pairingRows l (coord a) x = x a := by
  unfold pairingRows
  rw [total_single l nd _ a (cover a) (by
    intro i _ ne
    unfold coord
    rw [if_neg ne, mlz])]
  unfold coord
  rw [if_pos rfl, mlo]
private theorem rightCoord (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (a : I) (x : I → K) : pairingRows l x (coord a) = x a := by
  unfold pairingRows
  rw [total_single l nd _ a (cover a) (by
    intro i _ ne
    unfold coord
    rw [if_neg ne, mrz])]
  unfold coord
  rw [if_pos rfl, mro]
private theorem entryCoord (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (A : Mat I K) (a b : I) :
    pairingRows l (action l A (coord b)) (coord a) = A a b := by
  rw [rightCoord l nd cover]
  exact rightCoord l nd cover b (A a)
end Coordinates
theorem projection_candidate
    (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i * x i) ≠ 0)
    (m : Nat) (ni : Nat → I) (onto : ∀ a, ∃ i, i < m ∧ ni i = a)
    (one : ∀ i, i < m → ∀ j, j < m → ni i = ni j → i = j)
    (A : Mat I K) (sym : GraphSym A) (T : I → Prop)
    (t : Nat) (ys : Nat → I)
    (inj : ∀ i, i < t → ∀ j, j < t → ys i = ys j → i = j)
    (hit : ∀ i, i < t → T (ys i) ∧ ∃ z, T z ∧ z ≠ ys i ∧ A (ys i) z ≠ 0)
    (d : Nat) (ev : Nat → K)
    (dist : ∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j)
    (eigen : ∀ i, i < d → ∃ x, Eigen l A (ev i) x ∧ ∃ a, x a ≠ 0)
    (large : m < t+d) :
    ∃ i, i < d ∧ Visible l A (ev i) T := by
  classical
  let S := rowsSpace l positive
  let e : Nat → I → K := fun i => coord (ni i)
  let U : Nat → Prop := fun i => i < m ∧ T (ni i)
  let B := action l A
  let idx : I → Nat := fun a => Classical.choose (onto a)
  have ix : ∀ a, idx a < m ∧ ni (idx a) = a := fun a => Classical.choose_spec (onto a)
  have eval : ∀ i x, S.dot (e i) x = x (ni i) :=
    fun i x => leftCoord l nd cover (ni i) x
  have basis : ∀ x, SMPProjection.Sep S e m x := by
    intro x vanish
    funext a
    have h := vanish (idx a) (ix a).1
    rw [eval, (ix a).2] at h
    exact h
  have orth : ∀ i j, U i → U j → i ≠ j → S.dot (e i) (e j) = 0 := by
    intro i j hi hj ne
    rw [eval]
    exact if_neg (show ni i ≠ ni j from fun eq => ne (one _ hi.1 _ hj.1 eq))
  have self : ∀ x y, S.dot (B x) y = S.dot x (B y) := symAction l A sym
  have vectors : ∀ i, i < d → ∃ x, x ≠ 0 ∧ B x = S.sm (ev i) x := by
    intro i hi
    obtain ⟨x, h, a, ha⟩ := eigen i hi
    exact ⟨x, fun eq => ha (congrFun eq a), funext h⟩
  let pick := fun j => idx (ys j)
  have selected : ∀ j, j < t → SMPProjection.Nonisolated S B e U (pick j) := by
    intro j hj
    obtain ⟨hy, z, hz, nz', edge⟩ := hit j hj
    have uy : U (idx (ys j)) := ⟨(ix _).1, by rw [(ix _).2]; exact hy⟩
    have uz : U (idx z) := ⟨(ix _).1, by rw [(ix _).2]; exact hz⟩
    refine ⟨uy, idx z, uz, ?_, ?_⟩
    · intro eq
      exact nz' ((ix z).2.symm.trans ((congrArg ni eq).trans (ix (ys j)).2))
    · change pairingRows l (action l A (coord (ni (idx z)))) (coord (ni (idx (ys j)))) ≠ 0
      rw [entryCoord l nd cover, (ix z).2, (ix (ys j)).2]
      exact edge
  have distinct : ∀ i, i < t → ∀ j, j < t → i ≠ j → pick i ≠ pick j := by
    intro i hi j hj ne eq
    apply ne
    apply inj i hi j hj
    exact (ix (ys i)).2.symm.trans ((congrArg ni eq).trans (ix (ys j)).2)
  obtain ⟨i, hi, _, seen⟩ := SMPProjection.augmentation_candidate
    S e m basis U orth B self d ev dist vectors t pick selected distinct (by omega)
  refine ⟨i, hi, ?_⟩
  intro x hx nonzero
  obtain ⟨a, ha⟩ := nonzero
  have nx : x ≠ 0 := fun eq => ha (congrFun eq a)
  obtain ⟨u, v, hu, hv, ne, nu, nv⟩ := seen x nx (funext hx)
  rw [eval] at nu nv
  exact ⟨ni u, ni v, hu.2, hv.2, fun eq => ne (one _ hu.1 _ hv.1 eq), nu, nv⟩
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def Root (l : List I) (A : Mat I K) (r : K) : Prop :=
  ∃ z, Eigen l A r z ∧ ∃ i, z i ≠ 0
def Counts (l : List I) (A : Mat I K) (d : Nat) : Prop :=
  ∃ ev : Nat → K,
    (∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j) ∧
    ∀ r, Root l A r ↔ ∃ i, i < d ∧ ev i = r
private theorem mv_old_D (l : List I) (A : Mat I K) (s : K)
    (z : Option I → K) (i : I) :
    mv (lift l) (D A s) (some i) z = mv l A i (fun j => z (some j)) := by
  unfold mv
  rw [split_total]
  change 0 * z none + _ = _
  rw [mlz, alz]
  rfl
private theorem mv_new_D (l : List I) (A : Mat I K) (s : K)
    (z : Option I → K) :
    mv (lift l) (D A s) none z = s * z none := by
  unfold mv
  rw [split_total]
  change s * z none + total l (fun i => 0 * z (some i)) = _
  rw [total_zero l _ (fun _ _ => mlz _), arz]
theorem old_root_iff (l : List I) (A : Mat I K) (s r : K) :
    Root (lift l) (D A s) r ↔ Root l A r ∨ s = r := by
  constructor
  · rintro ⟨z, hz, i, hi⟩
    cases i with
    | none =>
      have he := hz none
      rw [mv_new_D] at he
      exact Or.inr (mul_cancel _ _ _ hi he)
    | some i =>
      left
      refine ⟨fun j => z (some j), ?_, i, hi⟩
      intro j
      exact (mv_old_D l A s z j).symm.trans (hz (some j))
  · rintro (⟨z, hz, i, hi⟩ | hs)
    · let w : Option I → K
        | none => 0
        | some j => z j
      refine ⟨w, ?_, some i, hi⟩
      intro j
      cases j with
      | none =>
        rw [mv_new_D]
        change s * 0 = r * 0
        rw [mrz, mrz]
      | some j =>
        rw [mv_old_D]
        exact hz j
    · subst r
      let w : Option I → K
        | none => 1
        | some _ => 0
      refine ⟨w, ?_, none, o_ne⟩
      intro j
      cases j with
      | none => exact mv_new_D l A s w
      | some j =>
        rw [mv_old_D]
        change total l (fun i => A j i * 0) = s * 0
        rw [total_zero l _ (fun _ _ => mrz _), mrz]
theorem count_repeat (l : List I) (A : Mat I K) (s : K) (d : Nat)
    (hc : Counts l A d) (h : Root l A s) :
    Counts (lift l) (D A s) d := by
  obtain ⟨ev, hi, he⟩ := hc
  refine ⟨ev, hi, ?_⟩
  intro r
  rw [old_root_iff, ← he r]
  exact ⟨fun e => e.elim id (fun hsr => hsr ▸ h), Or.inl⟩
theorem count_fresh (l : List I) (A : Mat I K) (s : K) (d : Nat)
    (hc : Counts l A d) (h : ¬ Root l A s) :
    Counts (lift l) (D A s) (d+1) := by
  obtain ⟨ev, hi, he⟩ := hc
  let ev' (i : Nat) := if i = d then s else ev i
  have hx (i : Nat) (hdi : i < d) : ev i ≠ s := fun eq =>
    h ((he s).mpr ⟨i, hdi, eq⟩)
  refine ⟨ev', ?_, ?_⟩
  · intro i hdi j hdj hij
    dsimp only [ev']
    split <;> split
    · omega
    · exact (hx _ (by omega)).symm
    · exact hx _ (by omega)
    · exact hi _ (by omega) _ (by omega) hij
  · intro r
    rw [old_root_iff, he r]
    constructor
    · rintro (⟨i, hid, hir⟩ | hsr)
      · refine ⟨i, by omega, ?_⟩
        dsimp only [ev']
        rw [if_neg (show i ≠ d by omega)]
        exact hir
      · exact ⟨d, by omega, by simp only [ev', if_pos rfl]; exact hsr⟩
    · rintro ⟨i, hid, hir⟩
      dsimp only [ev'] at hir
      split at hir
      · exact Or.inr hir
      · exact Or.inl ⟨i, by omega, hir⟩
theorem fresh (l : List I) (A : Mat I K) (d : Nat) (hc : Counts l A d) :
    ∃ s, ¬ Root l A s := by
  obtain ⟨ev, _, he⟩ := hc
  obtain ⟨s, hs⟩ := avoid ((List.range d).map ev)
  refine ⟨s, ?_⟩
  intro h
  obtain ⟨i, hid, hir⟩ := (he s).mp h
  exact hs (List.mem_map.mpr ⟨i, List.mem_range.mpr hid, hir⟩)
omit [One K] [Neg K] [Scalar K] in
theorem visible_fresh (l : List I) (A : Mat I K) (s : K) (T : I → Prop)
    (h : ¬ Root l A s) : Visible l A s T := by
  intro z hz hn
  exact False.elim (h ⟨z, hz, hn⟩)
end Augment
end
section
namespace NG.Release
open Augment
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I]
structure Enumeration (l : List I) (m : Nat) where
  nd : l.Nodup
  full : ∀ a, a ∈ l
  ni : Nat → I
  onto : ∀ a, ∃ i, i < m ∧ ni i = a
  inj : ∀ i, i < m → ∀ j, j < m → ni i = ni j → i = j
def Positive (l : List I) (K : Type) [Zero K] [Add K] [Mul K] :=
  ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i * x i) ≠ 0
def Realizes (l : List I) (G : I → I → Prop) (A : Mat I K) (d : Nat) :=
  exactGraph G A ∧ RelativeSMP l G A ∧ Counts l A d
omit [DecidableEq I] in
theorem count_le (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (A : Mat I K) (hs : GraphSym A) (d : Nat) (hc : Counts l A d) : d ≤ m := by
  obtain ⟨ev, dis, spec⟩ := hc
  have eig (i) (h : i < d) : Root l A (ev i) := (spec _).mpr ⟨i,h,rfl⟩
  apply Nat.le_of_not_lt
  intro hgt
  obtain ⟨i,hi,hv⟩ :=
    projection_candidate l u.nd u.full pos m u.ni u.onto u.inj A hs
      (fun _ => False) 0 u.ni (fun i hi => False.elim (by omega))
      (fun i hi => False.elim (by omega)) d ev dis eig (by omega)
  obtain ⟨x,hx,y⟩ := eig i hi
  obtain ⟨_,_,f,_⟩ := hv x hx y
  exact f
theorem root_lift (l : List I) (G : I → I → Prop) (T : I → Prop)
    (full : ∀ i, i ∈ l) (dB : Mat (Option I) K → Nat)
    (evalB : ∀ B c, GraphSym B → Counts (lift l) B c → dB B = c)
    (step : LocalStep l G T dB) (A : Mat I K) (d : Nat) (ha : Realizes l G A d)
    (r : K) (hv : Visible l A r T) (e : Nat) (hc : Counts (lift l) (D A r) e) :
    ∃ B, exactGraph (extended G T) B ∧ RelativeSMP (lift l) (extended G T) B ∧ dB B ≤ e := by
  obtain ⟨B,hb,sm,le⟩ := augment l full G T dB step A r ha.1 ha.2.1 hv
  rw [evalB _ e (startGraph G A r T ha.1).1 hc] at le
  exact ⟨B,hb,sm,le⟩
theorem vertexLaw (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (G : I → I → Prop) (loopless : ∀ i, ¬ G i i) (T : I → Prop)
    (A : Mat I K) (d : Nat) (ha : Realizes l G A d)
    (dB : Mat (Option I) K → Nat)
    (evalB : ∀ B c, GraphSym B → Counts (lift l) B c → dB B = c)
    (step : LocalStep l G T dB)
    (b : Nat) (lower : ∀ B, exactGraph (extended G T) B →
      RelativeSMP (lift l) (extended G T) B → b ≤ dB B) :
    m - d ≤ m + 1 - b ∧
    (m - d = m + 1 - b → ∀ a : Nat, ∀ g : Fin a → Option I,
      (∀ i j, g i = g j → i = j) →
      (∀ i, extended G T none (g i) ∧
        ∃ w, extended G T none w ∧ extended G T (g i) w) → a ≤ m + 1 - b) := by
  have dim := count_le l m u pos A ha.1.1 d ha.2.2
  constructor
  · obtain ⟨r,hr⟩ := fresh l A d ha.2.2
    obtain ⟨B,hb,sm,le⟩ := root_lift l G T u.full dB evalB step A d ha r
      (visible_fresh l A r T hr) (d+1) (count_fresh l A r d ha.2.2 hr)
    have := lower B hb sm
    omega
  intro eq a g hinj hg
  apply Nat.le_of_not_lt
  intro big
  let ys (i : Nat) : I :=
    if hi : i < a then (g ⟨i,hi⟩).getD (u.ni 0) else u.ni 0
  have atY (i : Nat) (hi : i < a) : g ⟨i,hi⟩ = some (ys i) := by
    have h := (hg ⟨i,hi⟩).1
    cases e : g ⟨i,hi⟩ with
    | none => rw [e] at h; exact False.elim h
    | some x => simp [ys,hi,e]
  have inj (i) (hi : i < a) (j) (hj : j < a) (h : ys i = ys j) : i = j :=
    congrArg Fin.val (hinj ⟨i,hi⟩ ⟨j,hj⟩ (by rw [atY i hi, atY j hj, h]))
  have hit (i) (hi : i < a) :
      T (ys i) ∧ ∃ z, T z ∧ z ≠ ys i ∧ A (ys i) z ≠ 0 := by
    have h := hg ⟨i,hi⟩
    rw [atY i hi] at h
    obtain ⟨hy,w,hw,hyw⟩ := h
    cases w with
    | none => exact False.elim hw
    | some z =>
      have hz : ys i ≠ z := by
        intro e
        subst z
        exact loopless (ys i) hyw
      exact ⟨hy,z,hw,Ne.symm hz, (ha.1.2 _ _ hz).mpr hyw⟩
  obtain ⟨ev,dis,spec⟩ := ha.2.2
  have eig (i) (h : i < d) : Root l A (ev i) := (spec _).mpr ⟨i,h,rfl⟩
  obtain ⟨i,hi,hv⟩ := projection_candidate l u.nd u.full pos m u.ni u.onto u.inj
    A ha.1.1 T a ys inj hit d ev dis eig (by omega)
  obtain ⟨B,hb,sm,le⟩ := root_lift l G T u.full dB evalB step A d ha (ev i) hv d
    (count_repeat l A (ev i) d ha.2.2 (eig i hi))
  have := lower B hb sm
  omega
end NG.Release
end
section
namespace Augment
open Scalar
variable {K I V : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def Annihilates (l : List I) (f : I → V → K) (z : I → K) : Prop :=
  ∀ x, total l (fun i => z i * f i x) = 0
def SparseOn (l : List I) (T : I → Prop) (z : I → K) : Prop :=
  ∀ i, i ∈ l → ∀ j, j ∈ l → T i → T j → i ≠ j → z i = 0 ∨ z j = 0
theorem direction (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup)
    (T : I → Prop) (y : I) (hy : y ∈ l) (ty : T y)
    (h : ∀ z : I → K, Annihilates l f z → SparseOn l T z → z y = 0) :
    ∃ x, (∀ i, i ∈ l → ¬ T i → f i x = 0) ∧ f y x ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro bad
  let p := fun i => decide (¬ T i)
  have hp (i : I) : p i = true ↔ ¬ T i := by
    unfold p
    exact decide_eq_true_iff
  have hv (x : V) (hx : ∀ i, i ∈ l.filter p → f i x = 0) : f y x = 0 := by
    apply Classical.byContradiction
    intro h0
    exact bad ⟨x,fun i hi nt => hx i (List.mem_filter.mpr ⟨hi,(hp i).mpr nt⟩),h0⟩
  obtain ⟨a,ha⟩ := represent op f hf (l.filter p) (nd_filter l p nd) (f y) (hf y) hv
  let d : I → K := fun i => if i = y then 1 else 0
  let z : I → K := fun i => d i + -(if p i then a i else 0)
  have zt (i : I) (ti : T i) : z i = d i := by
    have np : ¬p i = true := fun he => (hp i).mp he ti
    unfold z
    rw [if_neg np, nz, arz]
  have hz : Annihilates l f z := by
    intro x
    have hsingle : total l (fun i => d i * f i x) = f y x := by
      rw [total_single l nd _ y hy, show d y = 1 from if_pos rfl, mlo]
      intro i _ ne
      unfold d
      rw [if_neg ne, mlz]
    have hh : total l (fun i => z i * f i x) =
        total l (fun i => d i * f i x + -(if p i then a i * f i x else 0)) := by
      apply total_eq
      intro i _
      unfold z
      rw [mac, mnl]
      by_cases hpi : p i = true
      · rw [if_pos hpi, if_pos hpi]
      · rw [if_neg hpi, if_neg hpi, mlz]
    rw [hh, total_add, hsingle, total_neg, ← total_filter, ← ha x, ari]
  have hs : SparseOn l T z := by
    intro i _ j _ ti tj ne
    by_cases ei : i = y
    · have ej : j ≠ y := by intro ej; exact ne (ei.trans ej.symm)
      exact Or.inr ((zt j tj).trans (if_neg ej))
    · exact Or.inl ((zt i ti).trans (if_neg ei))
  have hy0 := h z hz hs
  rw [zt _ ty, show d y = 1 from if_pos rfl] at hy0
  exact o_ne hy0
theorem avoid_zeros (l : List I) (a b : I → K)
    (good : ∀ i, i ∈ l → a i ≠ 0 ∨ b i ≠ 0) :
    ∃ c, ∀ i, i ∈ l → a i + c*b i ≠ 0 := by
  classical
  have onebad (i : I) : ∃ t : K, b i ≠ 0 → a i + t*b i = 0 := by
    by_cases h : b i = 0
    · exact ⟨0,fun ne => (ne h).elim⟩
    · obtain ⟨c,hc⟩ := adjust (a i) (b i) 0 h
      exact ⟨c,fun _ => hc⟩
  let t := fun i => Classical.choose (onebad i)
  obtain ⟨c,hc⟩ := avoid (l.map t)
  refine ⟨c,?_⟩
  intro i hi h0
  by_cases he : b i = 0
  · rw [he, mrz, arz] at h0
    exact (good i hi).elim (fun h => h h0) (fun h => h he)
  · have ht : a i + t i*b i = 0 := Classical.choose_spec (onebad i) he
    have htc : t i = c := mul_cancel _ _ _ he (add_cancel _ _ _ (ht.trans h0.symm))
    exact hc (List.mem_map.mpr ⟨i,hi,htc⟩)
theorem activate (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup)
    (T : I → Prop) (x0 : V) (h0 : ∀ i, f i x0 = 0)
    (h : ∀ z : I → K, Annihilates l f z → SparseOn l T z →
      ∀ y, y ∈ l → T y → z y = 0) :
    ∃ x, ∀ i, i ∈ l → (f i x ≠ 0 ↔ T i) := by
  classical
  have partials (m : List I) (subset : ∀ i, i ∈ m → i ∈ l ∧ T i) :
      ∃ x, (∀ i, i ∈ l → ¬ T i → f i x = 0) ∧ (∀ i, i ∈ m → f i x ≠ 0) := by
    induction m with
    | nil => exact ⟨x0, fun i _ _ => h0 i, by simp⟩
    | cons y m ih =>
      obtain ⟨hy,ty⟩ := subset y (by simp)
      obtain ⟨x,hx,gx⟩ := ih (fun i hi => subset i (List.Mem.tail _ hi))
      obtain ⟨u,hu,gu⟩ := direction op f hf l nd T y hy ty (fun z hz hs => h z hz hs y hy ty)
      have ok : ∀ i, i ∈ y::m → f i x ≠ 0 ∨ f i u ≠ 0 := by
        intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i; exact Or.inr gu
        · exact Or.inl (gx i e)
      obtain ⟨c,hc⟩ := avoid_zeros (y::m) (fun i => f i x) (fun i => f i u) ok
      refine ⟨op x c u,?_,?_⟩
      · intro i hi nt
        rw [hf i, hx i hi nt, hu i hi nt, mrz, arz]
      · intro i hi
        rw [hf i]
        exact hc i hi
  let p := fun i => decide (T i)
  obtain ⟨x,hx,gx⟩ := partials (l.filter p) (by
    intro i hi
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    exact ⟨hm,of_decide_eq_true he⟩)
  exact ⟨x,fun i hi => ⟨fun hn =>
    Classical.byContradiction (fun nt => hn (hx i hi nt)),
    fun ti => gx i (List.mem_filter.mpr ⟨hi,decide_eq_true ti⟩)⟩⟩
theorem onto (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup) (x0 : V)
    (rank : ∀ z : I → K, Annihilates l f z → ∀ y, y ∈ l → z y = 0)
    (b : I → K) : ∃ x, ∀ i, i ∈ l → f i x = b i := by
  have partials (m : List I) (subset : ∀ i, i ∈ m → i ∈ l) :
      ∃ x, ∀ i, i ∈ m → f i x = b i := by
    induction m with
    | nil => exact ⟨x0,by simp⟩
    | cons y m ih =>
      have hy := subset y (by simp)
      obtain ⟨x,hx⟩ := ih (fun i hi => subset i (List.Mem.tail _ hi))
      obtain ⟨u,hu,gu⟩ := direction op f hf l nd (fun i => i = y) y hy rfl
        (fun z hz _ => rank z hz y hy)
      obtain ⟨c,hc⟩ := adjust (f y x) (f y u) (b y) gu
      refine ⟨op x c u,?_⟩
      intro i hi
      rw [hf i]
      by_cases e : i = y
      · subst i; exact hc
      · have him := (List.mem_cons.mp hi).resolve_left e
        rw [hx i him, hu i (subset i hi) e, mrz, arz]
  exact partials l (fun _ hi => hi)
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def combine (x : I → K) (c : K) (y : I → K) : I → K := fun i => x i + c*y i
def shifted (l : List I) (A : Mat I K) (r : K) (i : I) (x : I → K) :=
  r*x i + -(mv l A i x)
theorem linear_mv (l : List I) (A : Mat I K) (i : I) : Linear combine (mv l A i) := by
  intro x c y
  have h : mv l A i (combine x c y) =
      total l (fun j => A i j*x j + c*(A i j*y j)) := by
    apply total_eq
    intro j _
    unfold combine
    rw [mad,mul_swap (A i j) c]
  rw [h,total_add,total_mul]
  rfl
theorem linear_shift (l : List I) (A : Mat I K) (r : K) (i : I) :
    Linear combine (shifted l A r i) := by
  intro x c y
  unfold shifted
  rw [linear_mv, nadd, ← mnr c, mad c]
  change r*(x i+c*y i)+_ = _
  rw [mad r, mul_swap r c, exchange]
def unit [DecidableEq I] (y i : I) : K := if i = y then 1 else 0
theorem unit_mv [DecidableEq I] (l : List I) (nd : l.Nodup) (A : Mat I K)
    (i y : I) (hy : y ∈ l) : mv l A i (unit y) = A i y := by
  unfold mv
  rw [total_single l nd _ y hy]
  · unfold unit
    rw [if_pos rfl, mro]
  · intro j _ ne
    unfold unit
    rw [if_neg ne, mrz]
theorem left_eigen (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (r : K) (z : I → K)
    (hz : Annihilates l (shifted l A r) z) : Eigen l A r z := by
  classical
  intro y
  have e := hz (unit y)
  have h1 : total l (fun i => z i * shifted l A r i (unit y)) =
      total l (fun i => z i * (r * unit y i) + -(A y i * z i)) := by
    apply total_eq
    intro i _
    unfold shifted
    rw [unit_mv l nd _ _ _ (full y), ha i y, mad, mnr, mcm (z i) (A y i)]
  have h2 : total l (fun i => z i*(r*unit y i)) = r*z y := by
    rw [total_single l nd _ y (full y)]
    · unfold unit
      rw [if_pos rfl, mro, mcm]
    · intro i _ ne
      unfold unit
      rw [if_neg ne, mrz, mrz]
  rw [h1, total_add, h2, total_neg] at e
  have he := zero_of_sum _ _ e
  have hneg := congrArg Neg.neg he
  rw [nn, nn] at hneg
  exact hneg
theorem full_column (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (r : K) (T : I → Prop) (hv : Visible l A r T) :
    ∃ u : I → K, ∀ i, shifted l A r i u ≠ 0 ↔ T i := by
  have z0 (i : I) : shifted l A r i (fun _ => 0) = 0 := by
    unfold shifted mv
    rw [mrz, total_zero l _ (fun _ _ => mrz _), nz, arz]
  have hr : ∀ z, Annihilates l (shifted l A r) z → SparseOn l T z →
      ∀ y, y ∈ l → T y → z y = 0 := by
    intro z hz hs y _ _
    apply Classical.byContradiction
    intro ny
    have ez := left_eigen l nd full A ha r z hz
    obtain ⟨i,j,ti,tj,ne,ni,nj⟩ := hv z ez ⟨y,ny⟩
    exact (hs i (full i) j (full j) ti tj ne).elim ni nj
  obtain ⟨u,hu⟩ := activate combine (shifted l A r) (linear_shift l A r) l nd
    T (fun _ => 0) z0 hr
  exact ⟨u, fun i => hu i (full i)⟩
def bracket (l : List I) (X Y : Mat I K) : Mat I K :=
  fun i j => mm l X Y i j + -(mm l Y X i j)
theorem flip_mul (l : List I) (X Y : Mat I K) (hx : Skew X) (hy : GraphSym Y) (i j : I) :
    mm l X Y i j = -(mm l Y X j i) := by
  unfold mm
  rw [← total_neg]
  apply total_eq
  intro k _
  rw [hx i k, hy k j, mnl, mcm]
theorem sym_bracket (l : List I) (X Y : Mat I K) (hx : Skew X) (hy : GraphSym Y) :
    GraphSym (bracket l X Y) := by
  intro i j
  unfold bracket
  rw [flip_mul l X Y hx hy i j, flip_mul l X Y hx hy j i, acm]
def arrow (u : I → K) : Mat (Option I) K
  | none, none => 0
  | some i, none => u i
  | none, some i => -u i
  | some _, some _ => 0
theorem skew_arrow (u : I → K) : Skew (arrow u) := by
  intro i j
  cases i <;> cases j <;> simp [arrow,nz,nn]
theorem tangent_old (l : List I) (A : Mat I K) (r : K) (u : I → K) (i j : I) :
    bracket (lift l) (arrow u) (D A r) (some i) (some j) = 0 := by
  unfold bracket
  rw [old_left,old_right]
  change total l (fun k => 0*A k j) + -(total l (fun k => A i k * 0)) = 0
  rw [total_zero l _ (fun _ _ => mlz _), total_zero l _ (fun _ _ => mrz _), nz, arz]
theorem tangent_new (l : List I) (A : Mat I K) (ha : GraphSym A) (r : K) (u : I → K) :
    bracket (lift l) (arrow u) (D A r) none none = 0 := by
  unfold bracket
  have eq := flip_mul (lift l) _ _ (skew_arrow u) (sym_D A ha r) none none
  rw [← eq, diagonal_right]
  change 0 * r + 0 * r = 0
  rw [mlz, arz]
theorem tangent_col (l : List I) (A : Mat I K) (r : K) (u : I → K) (i : I) :
    bracket (lift l) (arrow u) (D A r) (some i) none = shifted l A r i u := by
  unfold bracket
  rw [col_left, col_right]
  rfl
theorem exact_tangent (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (r : K) (T : I → Prop) (hv : Visible l A r T) :
    ∃ X : Mat (Option I) K, Skew X ∧
      let B := bracket (lift l) X (D A r)
      GraphSym B ∧ B none none = 0 ∧ (∀ i j, B (some i) (some j) = 0) ∧
        (∀ i, B (some i) none ≠ 0 ↔ T i) ∧ (∀ i, B none (some i) ≠ 0 ↔ T i) := by
  obtain ⟨u,hu⟩ := full_column l nd full A ha r T hv
  have sb := sym_bracket (lift l) _ _ (skew_arrow u) (sym_D A ha r)
  refine ⟨arrow u,skew_arrow u,sb,tangent_new l A ha r u,tangent_old l A r u,?_,?_⟩
  · intro i
    rw [tangent_col]
    exact hu i
  · intro i
    rw [sb, tangent_col]
    exact hu i
end Augment
end
section
namespace Augment
open Scalar
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def addM (A B : Mat I K) : Mat I K := fun i j => A i j + B i j
def negM (A : Mat I K) : Mat I K := fun i j => - A i j
def combo (m : List J) (F : J → Mat I K) (p : J → K) : Mat I K :=
  fun i j => total m (fun e => p e * F e i j)
theorem mm_assoc (l : List I) (A B C : Mat I K) :
    mm l (mm l A B) C = mm l A (mm l B C) := by
  funext i j
  have h : mm l (mm l A B) C i j =
      total l (fun k => total l (fun u => A i u * B u k * C k j)) := by
    apply total_eq
    intro k _
    exact (total_mulr l (fun u => A i u * B u k) (C k j)).symm
  rw [h, total_swap]
  apply total_eq
  intro u _
  unfold mm
  rw [← total_mul]
  apply total_eq
  intro k _
  exact mas _ _ _
theorem trm_cycle (l : List I) (A B C : Mat I K) :
    trm l (mm l A B) C = trm l A (mm l B C) := by
  unfold trm
  rw [mm_assoc]
theorem trm_swap (l : List I) (A B : Mat I K) : trm l A B = trm l B A := by
  unfold trm mm
  rw [total_swap]
  apply total_eq
  intro j _
  apply total_eq
  intro i _
  exact mcm _ _
theorem trm_add (l : List I) (A B C : Mat I K) :
    trm l (addM A B) C = trm l A C + trm l B C := by
  unfold trm
  rw [← total_add]
  apply total_eq
  intro i _
  unfold mm
  rw [← total_add]
  apply total_eq
  intro j _
  exact mac _ _ _
theorem trm_neg (l : List I) (A B : Mat I K) :
    trm l (negM A) B = - trm l A B := by
  unfold trm
  rw [← total_neg]
  apply total_eq
  intro i _
  unfold mm
  rw [← total_neg]
  apply total_eq
  intro j _
  exact mnl _ _
theorem trm_bracket (l : List I) (A B C : Mat I K) :
    trm l (bracket l A B) C = trm l (bracket l C A) B := by
  change trm l (addM (mm l A B) (negM (mm l B A))) C =
    trm l (addM (mm l C A) (negM (mm l A C))) B
  rw [trm_add, trm_add, trm_neg, trm_neg]
  rw [trm_swap l (mm l A B), ← trm_cycle l C, trm_cycle l B, trm_swap l B]
theorem trm_combo (l : List I) (m : List J) (F : J → Mat I K) (p : J → K)
    (A : Mat I K) : trm l (combo m F p) A =
      total m (fun e => p e * trm l (F e) A) := by
  have h1 : trm l (combo m F p) A =
      total l (fun i => total m (fun e => p e * mm l (F e) A i i)) := by
    apply total_eq
    intro i _
    have h2 : mm l (combo m F p) A i i =
        total l (fun j => total m (fun e => p e * (F e i j * A j i))) := by
      apply total_eq
      intro j _
      unfold combo
      rw [← total_mulr]
      apply total_eq
      intro e _
      exact mas _ _ _
    rw [h2, total_swap]
    apply total_eq
    intro e _
    exact total_mul l _ _
  rw [h1,total_swap]
  apply total_eq
  intro e _
  exact total_mul l _ _
theorem flip_sym (l : List I) (A B : Mat I K) (ha : GraphSym A) (hb : GraphSym B) (i j : I) :
    mm l A B i j = mm l B A j i := by
  apply total_eq
  intro k _
  rw [ha i k, hb k j, mcm]
theorem skew_bracket (l : List I) (A B : Mat I K) (ha : GraphSym A) (hb : GraphSym B) :
    Skew (bracket l A B) := by
  intro i j
  unfold bracket
  rw [flip_sym l A B ha hb i j, flip_sym l B A hb ha i j, nadd, nn, acm]
variable [DecidableEq I]
theorem pow_comm (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (k : Nat) : mm l A (mpow l A k) = mm l (mpow l A k) A := by
  induction k with
  | zero =>
    funext i j
    have h1 : mm l A (mpow l A 0) i j = A i j := unit_mv l nd A i j (full j)
    rw [h1]
    symm
    unfold mm
    rw [total_single l nd _ i (full i)]
    · simp [mpow,mlo]
    · intro u _ ne
      simp [mpow,Ne.symm ne,mlz]
  | succ k ih =>
    rw [mpow, mm_assoc l A (mpow l A k), ← ih]
theorem sym_pow (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (k : Nat) : GraphSym (mpow l A k) := by
  induction k with
  | zero =>
    intro i j
    by_cases e : i = j
    · subst i; rfl
    · simp [mpow, e, Ne.symm e]
  | succ k ih =>
    intro i j
    rw [mpow, flip_sym l _ _ ha ih i j, ← pow_comm l nd full A k]
def single (a b : I) : Mat I K :=
  fun i j => if i = a ∧ j = b then 1 else 0
def skewSingle (a b : I) : Mat I K := addM (single a b) (negM (single b a))
def symSingle (p : I × I) : Mat I K := addM (single p.1 p.2) (single p.2 p.1)
omit [Add K] [Neg K] [Mul K] [Scalar K] in
theorem transpose_single (a b i j : I) :
    (single a b i j : K) = single b a j i := by
  simp [single, and_comm]
theorem skew_single (a b : I) : Skew (skewSingle a b : Mat I K) := by
  intro i j
  unfold skewSingle addM negM
  rw [transpose_single a b i j, transpose_single b a i j, nadd, nn, acm]
theorem sym_single (p : I × I) : GraphSym (symSingle p : Mat I K) := by
  intro i j
  unfold symSingle addM
  rw [transpose_single p.1 p.2 i j, transpose_single p.2 p.1 i j, acm]
theorem trm_single (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : I) (A : Mat I K) : trm l (single a b) A = A b a := by
  unfold trm
  rw [total_single l nd _ a (full a)]
  · unfold mm
    rw [total_single l nd _ b (full b)]
    · simp [single,mlo]
    · intro k _ ne
      simp [single,ne,mlz]
  · intro i _ ne
    apply total_zero
    intro j _
    simp [single,ne,mlz]
theorem comm_of_skew (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A Y : Mat I K) (ha : GraphSym A) (hy : GraphSym Y)
    (kill : ∀ X : Mat I K, Skew X → trm l Y (bracket l X A) = 0) :
    Comm l A Y := by
  intro i j
  have h := kill (skewSingle j i) (skew_single j i)
  rw [trm_swap, trm_bracket, trm_bracket, trm_swap] at h
  change trm l (addM (single j i) (negM (single i j))) (bracket l A Y) = 0 at h
  rw [trm_add, trm_neg, trm_single l nd full, trm_single l nd full,
      ← skew_bracket l A Y ha hy i j] at h
  have h0 := two _ h
  unfold bracket at h0
  have hn := zero_of_sum _ _ h0
  have e := congrArg Neg.neg hn
  rw [nn, nn] at e
  exact e.symm
end Augment
end
section
namespace Augment
open Scalar
variable {I J V K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
abbrev Param (I K : Type) [Neg K] := {X : Mat I K // Skew X} × (Nat → K)
def mix (x : Param I K) (c : K) (y : Param I K) : Param I K :=
  (⟨fun i j => x.1.val i j + c*y.1.val i j, by
    intro i j
    dsimp only
    rw [x.1.property i j, y.1.property i j, mnr, nadd]⟩, combine x.2 c y.2)
def zeroSkew : {X : Mat I K // Skew X} := ⟨fun _ _ => 0, fun _ _ => nz.symm⟩
def skewParam (X : Mat I K) (hx : Skew X) : Param I K := (⟨X,hx⟩,fun _ => 0)
def polyParam (k : Nat) : Param I K := (zeroSkew, unit k)
theorem lin_plus {op : V → K → V → V} {f g : V → K}
    (hf : Linear op f) (hg : Linear op g) : Linear op (fun x => f x + g x) := by
  intro x c y
  dsimp only
  rw [hf,hg,mad,exchange]
theorem lin_neg {op : V → K → V → V} {f : V → K}
    (hf : Linear op f) : Linear op (fun x => -f x) := by
  intro x c y
  dsimp only
  rw [hf,nadd,mnr]
theorem lin_mul {op : V → K → V → V} {f : V → K}
    (hf : Linear op f) (a : K) : Linear op (fun x => f x*a) := by
  intro x c y
  dsimp only
  rw [hf,mac,mas]
theorem lin_mul' {op : V → K → V → V} {f : V → K}
    (a : K) (hf : Linear op f) : Linear op (fun x => a*f x) := by
  intro x c y
  dsimp only
  rw [hf,mad,mul_swap a c]
theorem lin_total {op : V → K → V → V} (l : List J) {f : J → V → K}
    (hf : ∀ i, Linear op (f i)) :
    Linear op (fun x => total l (fun i => f i x)) := by
  intro x c y
  dsimp only
  rw [← total_mul, ← total_add]
  apply total_eq
  exact fun i _ => hf i x c y
variable [DecidableEq I]
def derivative (l : List I) (A : Mat I K) (x : Param I K) : Mat I K :=
  addM (bracket l x.1.val A) (combo (List.range l.length) (mpow l A) x.2)
def entry (l : List I) (A : Mat I K) (e : I × I) (x : Param I K) : K :=
  derivative l A x e.1 e.2
theorem entry_linear (l : List I) (A : Mat I K) (e : I × I) :
    Linear mix (entry l A e) := by
  have sk (i j : I) : Linear mix (fun x : Param I K => x.1.val i j) := fun _ _ _ => rfl
  have cf (k : Nat) : Linear mix (fun x : Param I K => x.2 k) := fun _ _ _ => rfl
  exact lin_plus
    (lin_plus
      (lin_total l (f := fun j (x : Param I K) => x.1.val e.1 j * A j e.2)
        (fun j => lin_mul (sk e.1 j) _))
      (lin_neg
        (lin_total l (f := fun j (x : Param I K) => A e.1 j * x.1.val j e.2)
          (fun j => lin_mul' _ (sk j e.2)))))
    (lin_total (List.range l.length) (f := fun k (x : Param I K) => x.2 k * mpow l A k e.1 e.2)
      (fun k => lin_mul (cf k) _))
theorem derivative_sym (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (x : Param I K) : GraphSym (derivative l A x) := by
  intro i j
  unfold derivative addM
  rw [sym_bracket l _ A x.1.property ha i j]
  apply congrArg
  apply total_eq
  intro k _
  rw [sym_pow l nd full A ha k i j]
theorem derivative_skew (l : List I) (A X : Mat I K) (hx : Skew X) :
    derivative l A (skewParam X hx) = bracket l X A := by
  funext i j
  change bracket l X A i j + total (List.range l.length) (fun k => 0*mpow l A k i j) = _
  rw [total_zero _ _ (fun _ _ => mlz _),arz]
theorem derivative_power (l : List I) (A : Mat I K) (k : Nat) (hk : k < l.length) :
    derivative l A (polyParam k) = mpow l A k := by
  funext i j
  change (total l (fun u => 0*A u j) + -(total l (fun u => A i u*0))) +
    total (List.range l.length) (fun h => unit k h * mpow l A h i j) = _
  rw [total_zero l _ (fun _ _ => mlz _), total_zero l _ (fun _ _ => mrz _),
    nz, arz, alz, total_single _ List.nodup_range _ k (List.mem_range.mpr hk)]
  · unfold unit
    rw [if_pos rfl,mlo]
  · intro h _ ne
    unfold unit
    rw [if_neg ne,mlz]
end Augment
end
section
namespace Augment
variable {I J : Type}
structure Oriented (m : List (I × I)) : Prop where
  nd : m.Nodup
  diff : ∀ e, e ∈ m → e.1 ≠ e.2
  noRev : ∀ e, e ∈ m → (e.2,e.1) ∉ m
structure Missing (G : I → I → Prop) (m : List (I × I)) : Prop extends Oriented m where
  omitPair : ∀ e, e ∈ m → ¬G e.1 e.2 ∧ ¬G e.2 e.1
theorem map_nd (l : List I) (f : I → J) (inj : ∀ x y, f x = f y → x = y) (nd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl⟩
    intro h
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    exact hi (inj _ _ e ▸ hu)
theorem lift_nd (l : List I) (nd : l.Nodup) : (lift l).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp, map_nd l some (fun _ _ e => Option.some.inj e) nd⟩
theorem lift_full (l : List I) (full : ∀ i, i ∈ l) : ∀ i, i ∈ lift l := by
  intro i
  cases i with
  | none => simp [lift]
  | some i => exact List.Mem.tail _ (List.mem_map.mpr ⟨i,full i,rfl⟩)
def upper : List I → List (I × I)
  | [] => []
  | i::l => l.map (fun j => (i,j)) ++ upper l
theorem upper_mem (l : List I) (e : I × I) (h : e ∈ upper l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [upper] at h
  | cons i l ih =>
    rw [upper] at h
    rcases List.mem_append.mp h with hm|ht
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact ⟨by simp, List.Mem.tail _ hu⟩
    · obtain ⟨h1,h2⟩ := ih ht
      exact ⟨List.Mem.tail _ h1,List.Mem.tail _ h2⟩
theorem upper_oriented (l : List I) (nd : l.Nodup) : Oriented (upper l) := by
  induction l with
  | nil => exact ⟨by simp [upper],by simp [upper],by simp [upper]⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have recL := ih hl
    rw [upper]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨map_nd l _ (fun _ _ e => congrArg Prod.snd e) hl, recL.nd, ?_⟩
      intro a ha b hb eq
      subst b
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      exact hi (upper_mem l _ hb).1
    · intro a ha
      rcases List.mem_append.mp ha with hm|ht
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        change i ≠ u
        intro he
        exact hi (he ▸ hu)
      · exact recL.diff _ ht
    · intro a ha he
      rcases List.mem_append.mp ha with hm|ht
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp he with hm|ht
        · obtain ⟨v,_,ev⟩ := List.mem_map.mp hm
          have eu : i = u := congrArg Prod.fst ev
          exact hi (eu ▸ hu)
        · exact hi (upper_mem l _ ht).2
      · rcases List.mem_append.mp he with hm|hr
        · obtain ⟨v,_,ev⟩ := List.mem_map.mp hm
          have eu : i = a.2 := congrArg Prod.fst ev
          exact hi (eu ▸ (upper_mem l _ ht).2)
        · exact recL.noRev a ht hr
theorem upper_cover (l : List I) (i j : I) (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) :
    (i,j) ∈ upper l ∨ (j,i) ∈ upper l := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [upper]
    rcases List.mem_cons.mp hi with ea|ei
    · subst a
      have h := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,h,rfl⟩)))
    rcases List.mem_cons.mp hj with ea|ej
    · subst a
      exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,ei,rfl⟩)))
    rcases ih ei ej with h|h
    · exact Or.inl (List.mem_append.mpr (Or.inr h))
    · exact Or.inr (List.mem_append.mpr (Or.inr h))
theorem enumerate_missing (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : I → I → Prop) (sym : ∀ i j, G i j → G j i) :
    ∃ m, Missing G m ∧ ∀ i j, i ≠ j → ¬ G i j → (i,j) ∈ m ∨ (j,i) ∈ m := by
  classical
  let p := fun e : I × I => decide (¬ G e.1 e.2)
  have ori := upper_oriented l nd
  refine ⟨(upper l).filter p,?_,?_⟩
  · constructor
    · exact ⟨nd_filter _ _ ori.nd,
        fun e he => ori.diff e (List.mem_filter.mp he).1,
        fun e he hr => ori.noRev e (List.mem_filter.mp he).1 (List.mem_filter.mp hr).1⟩
    · intro e he
      have eh : ¬ G e.1 e.2 := of_decide_eq_true (List.mem_filter.mp he).2
      exact ⟨eh,fun hr => eh (sym _ _ hr)⟩
  · intro i j ne ng
    rcases upper_cover l i j (full i) (full j) ne with h|h
    · exact Or.inl (List.mem_filter.mpr ⟨h,decide_eq_true ng⟩)
    · have n : ¬ G j i := fun he => ng (sym j i he)
      exact Or.inr (List.mem_filter.mpr ⟨h,decide_eq_true n⟩)
theorem extended_sym (G : I → I → Prop) (sym : ∀ i j, G i j → G j i)
    (T : I → Prop) : ∀ i j, extended G T i j → extended G T j i := by
  intro i j
  cases i <;> cases j
  · exact fun h => h
  · exact fun h => h
  · exact fun h => h
  · exact sym _ _
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I]
def witness (m : List (I × I)) (z : I × I → K) : Mat I K :=
  combo m symSingle z
theorem witness_sym (m : List (I × I)) (z : I × I → K) : GraphSym (witness m z) := by
  intro i j
  apply total_eq
  intro e _
  rw [sym_single e i j]
theorem witness_pat (m : List (I × I)) (z : I × I → K)
    (G : I → I → Prop) (hm : Missing G m) : Pat G (witness m z) := by
  constructor
  · intro i
    apply total_zero
    intro e he
    have ne := hm.diff e he
    have f : ¬ (i = e.1 ∧ i = e.2) := fun a => ne (a.1.symm.trans a.2)
    have g : ¬ (i = e.2 ∧ i = e.1) := fun a => ne (a.2.symm.trans a.1)
    unfold symSingle addM single
    rw [if_neg f, if_neg g, arz, mrz]
  · intro i j ij
    apply total_zero
    intro e he
    obtain ⟨n,r⟩ := hm.omitPair e he
    have f : ¬ (i = e.1 ∧ j = e.2) := by
      rintro ⟨a,b⟩
      rw [a,b] at ij
      exact n ij
    have g : ¬ (i = e.2 ∧ j = e.1) := by
      rintro ⟨a,b⟩
      rw [a,b] at ij
      exact r ij
    unfold symSingle addM single
    rw [if_neg f, if_neg g, arz, mrz]
theorem witness_entry (m : List (I × I)) (hm : Oriented m) (z : I × I → K)
    (e : I × I) (he : e ∈ m) : witness m z e.1 e.2 = z e := by
  unfold witness combo
  rw [total_single m hm.nd _ e he]
  · have ne := hm.diff e he
    simp [symSingle,addM,single,ne,arz,mro]
  · intro p hp ne
    have f : ¬ (e.1 = p.1 ∧ e.2 = p.2) := fun h => ne (Prod.ext h.1.symm h.2.symm)
    have g : ¬ (e.1 = p.2 ∧ e.2 = p.1) := by
      rintro ⟨a,b⟩
      have eq : p = (e.2,e.1) := Prod.ext b.symm a.symm
      exact hm.noRev e he (eq ▸ hp)
    unfold symSingle addM single
    rw [if_neg f, if_neg g, arz, mrz]
theorem witness_trace (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (m : List (I × I)) (z : I × I → K) (B : Mat I K) (hb : GraphSym B) :
    trm l (witness m z) B =
      total m (fun e => z e * B e.1 e.2) + total m (fun e => z e * B e.1 e.2) := by
  unfold witness
  rw [trm_combo, ← total_add]
  apply total_eq
  intro e _
  unfold symSingle
  rw [trm_add, trm_single l nd full, trm_single l nd full, hb e.2 e.1, mad]
theorem row_rank (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hs : RelativeSMP l G A)
    (m : List (I × I)) (hm : Missing G m)
    (z : I × I → K) (hz : Annihilates m (entry l A) z) (e : I × I) (he : e ∈ m) :
    z e = 0 := by
  let Y := witness m z
  have sy : GraphSym Y := witness_sym m z
  have ty (x : Param I K) : trm l Y (derivative l A x) = 0 := by
    have h : total m (fun p => z p * derivative l A x p.1 p.2) = 0 := hz x
    rw [witness_trace l nd full m z _ (derivative_sym l nd full A ha x), h, arz]
  have cy : Comm l A Y := by
    apply comm_of_skew l nd full A Y ha sy
    intro X hx
    have h := ty (skewParam X hx)
    rw [derivative_skew] at h
    exact h
  have tr : TraceTest l A Y := by
    intro k hk
    have h := ty (polyParam k)
    rw [derivative_power l A k hk] at h
    exact h
  have zero := hs Y sy (witness_pat m z G hm) cy tr
  exact (witness_entry m hm.toOriented z e he).symm.trans (zero _ _)
def OntoMissing (l : List I) (G : I → I → Prop) (A : Mat I K) : Prop :=
  ∀ B : Mat I K, GraphSym B → ∃ x : Param I K, ∀ i j, i ≠ j → ¬G i j →
    derivative l A x i j = B i j
theorem derivative_onto (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hg : ∀ i j, G i j → G j i)
    (hs : RelativeSMP l G A) : OntoMissing l G A := by
  intro B hb
  obtain ⟨m,hm,cover⟩ := enumerate_missing l nd full G hg
  obtain ⟨x,hx⟩ := onto mix (entry l A) (entry_linear l A) m hm.nd
    (polyParam 0) (row_rank l nd full A ha G hs m hm) (fun e => B e.1 e.2)
  refine ⟨x,?_⟩
  intro i j ne ng
  rcases cover i j ne ng with h|h
  · exact hx (i,j) h
  · rw [derivative_sym l nd full A ha x i j, hb i j]
    exact hx (j,i) h
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I]
def graph (A : Mat I K) (i j : I) := i ≠ j ∧ A i j ≠ 0
def SMP (l : List I) (A : Mat I K) := RelativeSMP l (graph A) A
omit [DecidableEq I] [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
theorem graph_sym (A : Mat I K) (ha : GraphSym A) : ∀ i j, graph A i j → graph A j i :=
  fun i j e => ⟨Ne.symm e.1, fun h => e.2 ((ha i j).trans h)⟩
def OnlyNew (T : I → Prop) (Y : Mat (Option I) K) : Prop :=
  GraphSym Y ∧ Y none none = 0 ∧ (∀ i j, Y (some i) (some j) = 0) ∧
    (∀ i, Y (some i) none ≠ 0 ↔ T i) ∧ (∀ i, Y none (some i) ≠ 0 ↔ T i)
def InKernel (G : I → I → Prop) (B : Mat I K) : Prop :=
  ∀ i j, i ≠ j → ¬G i j → B i j = 0
omit [DecidableEq I] [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
theorem only_new_kernel {T : I → Prop} {Y : Mat (Option I) K} (h : OnlyNew T Y)
    (G : I → I → Prop) : InKernel (extended G T) Y := by
  intro i j ne ng
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j => exact Classical.byContradiction (fun hn => ng ((h.2.2.2.2 j).mp hn))
  | some i =>
    cases j with
    | none => exact Classical.byContradiction (fun hn => ng ((h.2.2.2.1 i).mp hn))
    | some j => exact h.2.2.1 i j
structure Prepared (l : List I) (A : Mat I K) (r : K) (T : I → Prop) : Prop where
  symm : GraphSym (D A r)
  rel : RelativeSMP (lift l) (extended (graph A) T) (D A r)
  onto : OntoMissing (lift l) (extended (graph A) T) (D A r)
  tangent : ∃ x : Param (Option I) K, (∀ k, x.2 k = 0) ∧
    OnlyNew T (derivative (lift l) (D A r) x) ∧
    InKernel (extended (graph A) T) (derivative (lift l) (D A r) x)
theorem prepare (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (hs : SMP l A)
    (r : K) (T : I → Prop) (hv : Visible l A r T) : Prepared l A r T := by
  have sym := sym_D A ha r
  have rel := block_witness l (graph A) A r T hs hv
  refine ⟨sym,rel,derivative_onto _ (lift_nd _ nd) (lift_full _ full) _ sym _
    (extended_sym _ (graph_sym A ha) T) rel,?_⟩
  obtain ⟨X,hx,hb⟩ := exact_tangent l nd full A ha r T hv
  refine ⟨skewParam X hx, fun _ => rfl, ?_⟩
  rw [derivative_skew]
  exact ⟨hb, only_new_kernel (T := T) hb (graph A)⟩
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def matrixMix (B : Mat I K) (c : K) (C : Mat I K) : Mat I K :=
  fun i j => B i j + c*C i j
def zeroParam : Param I K := (zeroSkew, fun _ => 0)
def assemble (U : I × I → Param I K) (B : Mat I K) : List (I × I) → Param I K
  | [] => zeroParam
  | e :: m => mix (assemble U B m) (B e.1 e.2) (U e)
def sectionMap (m : List (I × I)) (U : I × I → Param I K) (B : Mat I K) :=
  assemble U B m
theorem linear_zero (f : Param I K → K) (hf : Linear mix f) : f zeroParam = 0 := by
  have h0 : mix (zeroParam : Param I K) 1 zeroParam = zeroParam := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      change 0 + (1:K)*0 = 0
      rw [mrz,arz]
    · funext k
      change 0 + (1:K)*0 = 0
      rw [mrz,arz]
  have e := hf zeroParam 1 zeroParam
  rw [h0, mlo] at e
  exact add_cancel _ _ 0 (e.symm.trans (arz _).symm)
theorem eval_assemble (f : Param I K → K) (hf : Linear mix f)
    (m : List (I × I)) (U : I × I → Param I K) (B : Mat I K) :
    f (assemble U B m) = total m (fun e => B e.1 e.2 * f (U e)) := by
  induction m with
  | nil => exact linear_zero f hf
  | cons e m ih => rw [assemble,hf,ih,total,acm]
theorem assemble_entry (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (i j : I) :
    (sectionMap m U B).1.val i j = total m (fun e => B e.1 e.2 * (U e).1.val i j) :=
  eval_assemble (fun x => x.1.val i j) (fun _ _ _ => rfl) m U B
theorem assemble_coeff (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (k : Nat) :
    (sectionMap m U B).2 k = total m (fun e => B e.1 e.2 * (U e).2 k) :=
  eval_assemble (fun x => x.2 k) (fun _ _ _ => rfl) m U B
theorem assemble_linear_entry (f : Param I K → K) (hf : Linear mix f)
    (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (c : K) (C : Mat I K) :
    f (sectionMap m U (matrixMix B c C)) = f (mix (sectionMap m U B) c (sectionMap m U C)) := by
  unfold sectionMap
  rw [hf, eval_assemble f hf, eval_assemble f hf, eval_assemble f hf, ← total_mul, ← total_add]
  apply total_eq
  intro e _
  unfold matrixMix
  rw [mac,mas]
theorem assemble_linear (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (c : K) (C : Mat I K) :
    sectionMap m U (matrixMix B c C) = mix (sectionMap m U B) c (sectionMap m U C) := by
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    exact assemble_linear_entry (fun x => x.1.val i j) (fun _ _ _ => rfl) m U B c C
  · funext k
    exact assemble_linear_entry (fun x => x.2 k) (fun _ _ _ => rfl) m U B c C
def trim (n : Nat) (x : Param I K) : Param I K :=
  (x.1,fun k => if k < n then x.2 k else 0)
omit [One K] [Add K] [Mul K] [Scalar K] in
theorem trim_out (n : Nat) (x : Param I K) (k : Nat) (hk : n ≤ k) : (trim n x).2 k = 0 :=
  if_neg (Nat.not_lt.mpr hk)
variable [DecidableEq I]
omit [Scalar K] in
theorem trim_derivative (l : List I) (A : Mat I K) (x : Param I K) :
    derivative l A (trim l.length x) = derivative l A x := by
  funext i j
  unfold derivative addM
  change bracket l x.1.val A i j + _ = _
  apply congrArg
  apply total_eq
  intro k hk
  change (if k < l.length then x.2 k else 0)*_ = _
  rw [if_pos (List.mem_range.mp hk)]
theorem sym_unit_at (m : List (I × I)) (hm : Oriented m)
    (p : I × I) (hp : p ∈ m) (e : I × I) (he : e ∈ m) :
    (symSingle e p.1 p.2 : K) = if e = p then 1 else 0 := by
  by_cases ep : e = p
  · subst e
    simp [symSingle,addM,single,hm.diff p hp,arz]
  · have f : ¬ (p.1 = e.1 ∧ p.2 = e.2) := fun h => ep (Prod.ext h.1.symm h.2.symm)
    have g : ¬ (p.1 = e.2 ∧ p.2 = e.1) := by
      rintro ⟨a,b⟩
      have eq : e = (p.2,p.1) := Prod.ext b.symm a.symm
      exact hm.noRev p hp (eq ▸ he)
    unfold symSingle addM single
    rw [if_neg f,if_neg g,arz,if_neg ep]
structure IsRightInverse (l : List I) (G : I → I → Prop) (A : Mat I K)
    (R : Mat I K → Param I K) : Prop where
  linear : ∀ B c C, R (matrixMix B c C) = mix (R B) c (R C)
  bounded : ∀ B k, l.length ≤ k → (R B).2 k = 0
  right : ∀ B, GraphSym B → ∀ i j, i ≠ j → ¬ G i j → derivative l A (R B) i j = B i j
theorem finite_section (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hg : ∀ i j, G i j → G j i)
    (surj : OntoMissing l G A) :
    ∃ (m : List (I × I)) (U : I × I → Param I K),
      Missing G m ∧
      (∀ i j, i ≠ j → ¬ G i j → (i,j) ∈ m ∨ (j,i) ∈ m) ∧
      (∀ e k, l.length ≤ k → (U e).2 k = 0) ∧
      (∀ e i j, i ≠ j → ¬ G i j → derivative l A (U e) i j = symSingle e i j) ∧
      IsRightInverse l G A (sectionMap m U) := by
  classical
  obtain ⟨m,hm,cover⟩ := enumerate_missing l nd full G hg
  have choice (e : I × I) := surj (symSingle e) (sym_single e)
  let U := fun e => trim l.length (Classical.choose (choice e))
  have bnd (e : I × I) (k : Nat) (hk : l.length ≤ k) : (U e).2 k = 0 := trim_out _ _ k hk
  have pre (e : I × I) (i j : I) (ne : i ≠ j) (ng : ¬ G i j) :
      derivative l A (U e) i j = symSingle e i j := by
    unfold U
    rw [trim_derivative]
    exact Classical.choose_spec (choice e) i j ne ng
  refine ⟨m,U,hm,cover,bnd,pre,assemble_linear m U,?_,?_⟩
  · intro B k hk
    rw [assemble_coeff]
    apply total_zero
    intro e _
    rw [bnd e k hk, mrz]
  · intro B hb
    have ok (p : I × I) (hp : p ∈ m) :
        derivative l A (sectionMap m U B) p.1 p.2 = B p.1 p.2 := by
      have eval := eval_assemble (entry l A p) (entry_linear l A p) m U B
      change derivative l A (sectionMap m U B) p.1 p.2 =
        total m (fun e => B e.1 e.2 * derivative l A (U e) p.1 p.2) at eval
      rw [eval,total_single m hm.nd _ p hp]
      · rw [pre p _ _ (hm.diff _ hp) (hm.omitPair _ hp).1,
          sym_unit_at m hm.toOriented _ hp _ hp, if_pos rfl, mro]
      · intro e he ne
        rw [pre e _ _ (hm.diff _ hp) (hm.omitPair _ hp).1,
          sym_unit_at m hm.toOriented _ hp _ he, if_neg ne, mrz]
    intro i j ne ng
    rcases cover i j ne ng with h|h
    · exact ok (i,j) h
    · rw [derivative_sym l nd full A ha _ i j,hb i j]
      exact ok (j,i) h
theorem linear_section (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hg : ∀ i j, G i j → G j i)
    (hs : RelativeSMP l G A) : ∃ R, IsRightInverse l G A R := by
  obtain ⟨m,U,_,_,_,_,hr⟩ := finite_section l nd full A ha G hg
    (derivative_onto l nd full A ha G hg hs)
  exact ⟨sectionMap m U,hr⟩
theorem prepare_section (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (hs : SMP l A)
    (r : K) (T : I → Prop) (hv : Visible l A r T) :
    Prepared l A r T ∧
      ∃ R, IsRightInverse (lift l) (extended (graph A) T) (D A r) R := by
  have h := prepare l nd full A ha hs r T hv
  exact ⟨h,linear_section _ (lift_nd _ nd) (lift_full _ full) _ h.symm _
    (extended_sym _ (graph_sym A ha) T) h.rel⟩
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def allPairs (l : List I) : List (I × I) :=
  l.flatMap (fun i => l.map (fun j => (i,j)))
theorem allPairs_full (l : List I) (full : ∀ i, i ∈ l) (i j : I) :
    (i,j) ∈ allPairs l :=
  List.mem_flatMap.mpr ⟨i,full i,List.mem_map.mpr ⟨j,full j,rfl⟩⟩
def matrixCoord (e : I × I) (Y : Mat I K) := Y e.1 e.2
def admissible (G : I → I → Prop) (Y : Mat I K) := GraphSym Y ∧ Pat G Y
theorem admissible_closed (G : I → I → Prop) (X : Mat I K) (c : K) (Y : Mat I K)
    (hx : admissible G X) (hy : admissible G Y) : admissible G (matrixMix X c Y) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold matrixMix
    rw [hx.1 i j,hy.1 i j]
  · intro i
    unfold matrixMix
    rw [hx.2.1 i,hy.2.1 i,mrz,arz]
  · intro i j h
    unfold matrixMix
    rw [hx.2.2 i j h,hy.2.2 i j h,mrz,arz]
omit [Zero K] [One K] [Neg K] [Scalar K] in
theorem lin_coord (i j : I) : Linear matrixMix (fun Y : Mat I K => Y i j) :=
  fun _ _ _ => rfl
theorem lin_mul_l (l : List I) (A : Mat I K) (i j : I) :
    Linear matrixMix (fun Y => mm l A Y i j) :=
  lin_total l (f := fun k (Y : Mat I K) => A i k * Y k j)
    (fun k => lin_mul' _ (lin_coord k j))
theorem lin_mul_r (l : List I) (A : Mat I K) (i j : I) :
    Linear matrixMix (fun Y => mm l Y A i j) :=
  lin_total l (f := fun k (Y : Mat I K) => Y i k * A k j)
    (fun k => lin_mul (lin_coord i k) _)
variable [DecidableEq I]
def equations (l : List I) (A : Mat I K) : (I × I) ⊕ Nat → Mat I K → K
  | .inl e, Y => bracket l A Y e.1 e.2
  | .inr k, Y => if k < l.length then trm l Y (mpow l A k) else 0
theorem equations_linear (l : List I) (A : Mat I K) (j : (I × I) ⊕ Nat) :
    Linear matrixMix (equations l A j) := by
  cases j with
  | inl e =>
    exact lin_plus (lin_mul_l l A e.1 e.2) (lin_neg (lin_mul_r l A e.1 e.2))
  | inr k =>
    by_cases hk : k < l.length
    · have h : equations l A (.inr k) = (fun Y => trm l Y (mpow l A k)) := by
        funext Y
        rw [equations,if_pos hk]
      rw [h]
      exact lin_total l (f := fun i (Y : Mat I K) => mm l Y (mpow l A k) i i)
        (fun i => lin_mul_r l _ i i)
    · intro X c Y
      simp [equations,hk,mrz,arz]
theorem equations_iff (l : List I) (A Y : Mat I K) :
    (∀ j, equations l A j Y = 0) ↔ Comm l A Y ∧ TraceTest l A Y := by
  constructor
  · intro h
    constructor
    · intro i j
      have he := h (.inl (i,j))
      change mm l A Y i j + -(mm l Y A i j) = 0 at he
      have e := congrArg Neg.neg (zero_of_sum _ _ he)
      rw [nn,nn] at e
      exact e.symm
    · intro k hk
      have he := h (.inr k)
      rw [equations,if_pos hk] at he
      exact he
  · rintro ⟨hc,ht⟩ j
    cases j with
    | inl e =>
      rw [equations,bracket,hc,ari]
    | inr k =>
      rw [equations]
      split
      · exact ht k (by assumption)
      · rfl
theorem equations_zero (l : List I) (full : ∀ i, i ∈ l) (Y : Mat I K)
    (hz : ∀ p, p ∈ allPairs l → matrixCoord p Y = 0)
    (A : Mat I K) (e : (I × I) ⊕ Nat) : equations l A e Y = 0 := by
  have h0 (i j : I) : Y i j = 0 := hz (i,j) (allPairs_full l full i j)
  have fixed : matrixMix Y 1 Y = Y := by
    funext i j
    unfold matrixMix
    rw [h0,mrz,arz]
  have h := equations_linear l A e Y 1 Y
  rw [fixed,mlo] at h
  exact add_cancel _ _ 0 (h.symm.trans (arz _).symm)
theorem equations_base (l : List I) (G : I → I → Prop)
    (A : Mat I K) (hs : RelativeSMP l G A)
    (Y : Mat I K) (hy : admissible G Y) (hz : ∀ j, equations l A j Y = 0) :
    ∀ p, p ∈ allPairs l → matrixCoord p Y = 0 := by
  obtain ⟨hc,ht⟩ := (equations_iff l A Y).mp hz
  exact fun p _ => hs Y hy.1 hy.2 hc ht p.1 p.2
end Augment
end
section
namespace Augment
open Scalar
variable {U K V C D : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
structure NearLaws (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop) : Prop where
  top : Near (fun _ => True)
  mono : ∀ {p q : U → Prop}, Near p → (∀ u, p u → q u) → Near q
  inter : ∀ {p q : U → Prop}, Near p → Near q → Near (fun u => p u ∧ q u)
  const : ∀ c : K, Cont (fun _ => c)
  add : ∀ {f g : U → K}, Cont f → Cont g → Cont (fun u => f u + g u)
  neg : ∀ {f : U → K}, Cont f → Cont (fun u => -(f u))
  mul : ∀ {f g : U → K}, Cont f → Cont g → Cont (fun u => f u * g u)
  nonzero : ∀ {f : U → K}, Cont f → f u0 ≠ 0 → Near (fun u => f u ≠ 0)
private def elimRow (a b : V → K) (x v : V) := a x * b v + -(b x * a v)
private theorem elimLinear {op : V → K → V → V} {a b : V → K}
    (ha : Linear op a) (hb : Linear op b) (x : V) :
    Linear op (elimRow a b x) := by
  intro v c w
  unfold elimRow
  rw [hb, ha, mad, mad (b x), nadd, mul_swap (a x) c, mul_swap (b x) c,
      mad c, mnr, exchange]
private theorem elimSelf (a b : V → K) (x : V) : elimRow a b x x = 0 := by
  rw [elimRow, mcm (b x), ari]
private theorem elimZero {a b : V → K} (x : V) {v : V}
    (ha : a v = 0) (hb : b v = 0) : elimRow a b x v = 0 := by
  rw [elimRow, ha, hb, mrz, mrz, nz, arz]
private theorem rightZero {a b : K} (hb : b ≠ 0) (h : a*b = 0) : a = 0 :=
  mul_cancel a 0 b hb (h.trans (mlz b).symm)
private theorem elimRecover {a b : V → K} {x v : V}
    (hx : a x ≠ 0) (hv : a v = 0) (he : elimRow a b x v = 0) :
    b v = 0 := by
  rw [elimRow, hv, mrz, nz, arz, mcm] at he
  exact rightZero hx he
private theorem elimShift {op : V → K → V → V} {a b : V → K}
    (ha : Linear op a) (hb : Linear op b) (x v : V) (c : K)
    (he : elimRow a b x v = 0) : elimRow a b x (op v c x) = 0 := by
  rw [elimLinear ha hb x, he, elimSelf, mrz, arz]
theorem rank_open (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop)
    (H : NearLaws u0 Near Cont)
    (op : V → K → V → V) (coord : C → V → K) (l : List C)
    (cl : ∀ i, Linear op (coord i))
    (P : V → Prop) (pclosed : ∀ x c y, P x → P y → P (op x c y))
    (f : D → U → V → K)
    (lin : ∀ i u, Linear op (f i u))
    (cont : ∀ i v, Cont (fun u => f i u v))
    (zero : ∀ v, P v → (∀ i, i ∈ l → coord i v = 0) → ∀ j u, f j u v = 0)
    (base : ∀ v, P v → (∀ j, f j u0 v = 0) → ∀ i, i ∈ l → coord i v = 0) :
    Near (fun u => ∀ v, P v → (∀ j, f j u v = 0) → ∀ i, i ∈ l → coord i v = 0) := by
  induction l generalizing P f with
  | nil =>
    apply H.mono H.top
    intro u _ v _ _ i hi
    cases hi
  | cons g l ih =>
    by_cases existsPivot : ∃ x, P x ∧ coord g x ≠ 0
    · obtain ⟨x, px, gx⟩ := existsPivot
      have pick : ∃ j, f j u0 x ≠ 0 := by
        apply Classical.byContradiction
        intro no
        apply gx
        apply base x px _ g (List.Mem.head _)
        intro j
        exact Classical.byContradiction (fun h => no ⟨j,h⟩)
      obtain ⟨j, pivot⟩ := pick
      let Q (v : V) := P v ∧ coord g v = 0
      have qclosed : ∀ v c w, Q v → Q w → Q (op v c w) := by
        intro v c w hv hw
        refine ⟨pclosed _ _ _ hv.1 hw.1, ?_⟩
        rw [cl, hv.2, hw.2, mrz, arz]
      let F (i : D) (u : U) := elimRow (f j u) (f i u) x
      have flin : ∀ i u, Linear op (F i u) :=
        fun i u => elimLinear (lin j u) (lin i u) x
      have fcont : ∀ i v, Cont (fun u => F i u v) := by
        intro i v
        exact H.add (H.mul (cont j x) (cont i v)) (H.neg (H.mul (cont i x) (cont j v)))
      have fzero : ∀ v, Q v → (∀ i, i ∈ l → coord i v = 0) → ∀ i u, f i u v = 0 := by
        intro v hv cv
        apply zero v hv.1
        intro i hi
        rcases List.mem_cons.mp hi with h|h
        · subst i
          exact hv.2
        · exact cv i h
      have fbase : ∀ v, Q v → (∀ i, F i u0 v = 0) → ∀ a, a ∈ l → coord a v = 0 := by
        intro v hv fv a ha
        obtain ⟨c, hc⟩ := adjust (f j u0 v) (f j u0 x) 0 pivot
        have hrow : f j u0 (op v c x) = 0 := by
          rw [lin, hc]
        have hall (i) : f i u0 (op v c x) = 0 :=
          elimRecover pivot hrow (elimShift (lin j u0) (lin i u0) x v c (fv i))
        have hz := base (op v c x) (pclosed _ _ _ hv.1 px) hall
        have hz0 := hz g (List.Mem.head _)
        rw [cl, hv.2, alz] at hz0
        have hc0 := rightZero gx hz0
        have he := hz a (List.Mem.tail _ ha)
        rw [cl, hc0, mlz, arz] at he
        exact he
      have step := ih Q qclosed F flin fcont
        (fun v hv cv i u => elimZero x (fzero v hv cv j u) (fzero v hv cv i u)) fbase
      apply H.mono (H.inter (H.nonzero (cont j x) pivot) step)
      intro u hu v pv fv a ha
      obtain ⟨c, hc⟩ := adjust (coord g v) (coord g x) 0 gx
      have hq : Q (op v c x) := by
        refine ⟨pclosed _ _ _ pv px, ?_⟩
        rw [cl, hc]
      have hF (i) : F i u (op v c x) = 0 :=
        elimShift (lin j u) (lin i u) x v c (elimZero x (fv j) (fv i))
      have tail := hu.2 (op v c x) hq hF
      have hj := fzero (op v c x) hq tail j u
      rw [lin, fv, alz] at hj
      have hc0 := rightZero hu.1 hj
      have goal : coord a (op v c x) = 0 := by
        rcases List.mem_cons.mp ha with h|h
        · subst a
          exact hq.2
        · exact tail a h
      rw [cl, hc0, mlz, arz] at goal
      exact goal
    · have vanishes : ∀ v, P v → coord g v = 0 := by
        intro v hv
        exact Classical.byContradiction (fun hn => existsPivot ⟨v,hv,hn⟩)
      have z : ∀ v, P v → (∀ i, i ∈ l → coord i v = 0) → ∀ j u, f j u v = 0 := by
        intro v hv h
        apply zero v hv
        intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i
          exact vanishes v hv
        · exact h i e
      have step := ih P pclosed f lin cont z
        (fun v hv fv i hi => base v hv fv i (List.Mem.tail _ hi))
      apply H.mono step
      intro u hu v hv fv i hi
      rcases List.mem_cons.mp hi with e|e
      · subst i
        exact vanishes v hv
      · exact hu v hv fv i e
end Augment
end
section
namespace Augment
open Scalar
variable {I J K U : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {u0 : U} {N : (U → Prop) → Prop} {C : (U → K) → Prop}
omit [One K] [Scalar K] in
theorem cont_total (H : NearLaws u0 N C) (l : List J)
    (f : J → U → K) (hf : ∀ j, C (f j)) :
    C (fun u => total l (fun j => f j u)) := by
  induction l with
  | nil => exact H.const 0
  | cons j l ih => exact H.add (hf j) ih
omit [One K] [Scalar K] in
theorem cont_mm (H : NearLaws u0 N C) (l : List I) (A B : U → Mat I K)
    (ha : ∀ i j, C (fun u => A u i j)) (hb : ∀ i j, C (fun u => B u i j))
    (i j : I) : C (fun u => mm l (A u) (B u) i j) :=
  cont_total H l (fun k u => A u i k * B u k j) (fun k => H.mul (ha i k) (hb k j))
omit [One K] [Scalar K] in
theorem cont_trm (H : NearLaws u0 N C) (l : List I) (A B : U → Mat I K)
    (ha : ∀ i j, C (fun u => A u i j)) (hb : ∀ i j, C (fun u => B u i j)) :
    C (fun u => trm l (A u) (B u)) :=
  cont_total H l (fun i u => mm l (A u) (B u) i i) (fun i => cont_mm H l A B ha hb i i)
variable [DecidableEq I]
omit [Scalar K] in
theorem cont_power (H : NearLaws u0 N C) (l : List I)
    (A : U → Mat I K) (ha : ∀ i j, C (fun u => A u i j)) (k : Nat) :
    ∀ i j, C (fun u => mpow l (A u) k i j) := by
  induction k with
  | zero =>
    intro i j
    exact H.const (if i = j then 1 else 0)
  | succ k ih =>
    exact cont_mm H l A (fun u => mpow l (A u) k) ha ih
omit [Scalar K] in
theorem cont_equations (H : NearLaws u0 N C) (l : List I)
    (A : U → Mat I K) (ha : ∀ i j, C (fun u => A u i j))
    (e : (I × I) ⊕ Nat) (Y : Mat I K) : C (fun u => equations l (A u) e Y) := by
  have constY : ∀ i j, C (fun _ => Y i j) := fun i j => H.const (Y i j)
  cases e with
  | inl ij =>
    exact H.add (cont_mm H l A (fun _ => Y) ha constY ij.1 ij.2)
      (H.neg (cont_mm H l (fun _ => Y) A constY ha ij.1 ij.2))
  | inr k =>
    by_cases hk : k < l.length
    · simp only [equations, if_pos hk]
      exact cont_trm H l (fun _ => Y) (fun u => mpow l (A u) k) constY (cont_power H l A ha k)
    · simp only [equations, if_neg hk]
      exact H.const 0
theorem smp_open (l : List I) (full : ∀ i, i ∈ l) (G : I → I → Prop)
    (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop)
    (H : NearLaws u0 Near Cont) (A : U → Mat I K)
    (h : ∀ i j, Cont (fun u => A u i j)) (hs : RelativeSMP l G (A u0)) :
    Near (fun u => RelativeSMP l G (A u)) := by
  have step := rank_open u0 Near Cont H matrixMix
    (matrixCoord (I := I) (K := K)) (allPairs l)
    (fun e => lin_coord e.1 e.2) (admissible G) (admissible_closed G)
    (fun j u => equations l (A u) j)
    (fun j u => equations_linear l (A u) j)
    (cont_equations H l A h)
    (fun Y _ hy e u => equations_zero l full Y hy (A u) e)
    (equations_base l G (A u0) hs)
  apply H.mono step
  intro u hu Y sy py cy ty i j
  exact hu Y ⟨sy,py⟩ ((equations_iff l (A u) Y).mpr ⟨cy,ty⟩) (i,j)
    (allPairs_full l full i j)
theorem smp_lift_open (l : List I) (full : ∀ i, i ∈ l)
    (A : Mat I K) (hs : SMP l A) (r : K) (T : I → Prop) (hv : Visible l A r T)
    (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop)
    (H : NearLaws u0 Near Cont) (B : U → Mat (Option I) K)
    (h : ∀ i j, Cont (fun u => B u i j)) (base : B u0 = D A r) :
    Near (fun u => RelativeSMP (lift l) (extended (graph A) T) (B u)) := by
  apply smp_open (lift l) (lift_full l full) _ u0 Near Cont H B h
  rw [base]
  exact block_witness l _ A r T hs hv
end Augment
end
section
namespace NG.Release
open Augment NG.Local
variable {I J K E R : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I] [DecidableEq J]
variable [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R]
omit [One K] [Scalar K] [DecidableEq J]
  [Add E] [Neg E] in
theorem nearAll {N : (E → Prop) → Prop} {C : (E → K) → Prop}
    (H : NearLaws 0 N C) (s : List J) (full : ∀ j, j ∈ s)
    (p : E → J → Prop) (h : ∀ j, N (fun x => p x j)) :
    N (fun x => ∀ j, p x j) := by
  have aux (l : List J) : N (fun x => ∀ j, j ∈ l → p x j) := by
    induction l with
    | nil => exact H.mono H.top (by simp)
    | cons i l ih =>
      apply H.mono (H.inter (h i) ih)
      intro x hx j hj
      rcases List.mem_cons.mp hj with rfl | a
      · exact hx.1
      · exact hx.2 j a
  exact H.mono (aux s) fun x hx j => hx j (full j)
omit [Add E] [Neg E] in
theorem keep_near (l : List I) (full : ∀ i, i ∈ l) (G : I → I → Prop)
    (T : I → Prop) (X : Mat (Option I) K) (hs : safe l G T X)
    (N : (E → Prop) → Prop) (C : (E → K) → Prop) (H : NearLaws 0 N C)
    (B : E → Mat (Option I) K) (bc : ∀ i j, C (fun x => B x i j)) (b0 : B 0 = X) :
    N (fun x => keep l G T X (B x)) := by
  subst X
  have persist (F : Option I → Option I → Prop) :=
    smp_open (lift l) (lift_full l full) F 0 N C H B bc
  have rank : N (fun x => safe l G T (B x)) := by
    refine H.inter (persist _ hs.1) ?_
    apply nearAll H l full (fun x y => T y →
      RelativeSMP (lift l) (extended G (cut T y)) (B x))
    intro y
    by_cases ht : T y
    · exact H.mono (persist _ (hs.2 y ht)) fun _ hr _ => hr
    · exact H.mono H.top fun _ _ hy => (ht hy).elim
  refine H.inter rank ?_
  apply nearAll H (lift l) (lift_full l full) (fun x i =>
    ∀ j, B 0 i j ≠ 0 → B x i j ≠ 0)
  intro i
  apply nearAll H (lift l) (lift_full l full) (fun x j => B 0 i j ≠ 0 → B x i j ≠ 0)
  intro j
  by_cases a : B 0 i j ≠ 0
  · exact H.mono (H.nonzero (bc i j) a) fun _ hb _ => hb
  · exact H.mono H.top fun _ _ h => (a h).elim
structure Chart (l : List J) (H : J → J → Prop) (X : Mat J K)
    (S : Mat J K → Param J K) (B : E → Mat J K) (R : Type)
    [Zero R] [Add R] [LE R] where
  n : E → R
  order : Radii R
  norm : NormLaws n
  N : (E → Prop) → Prop
  C : (E → K) → Prop
  nh : NearLaws 0 N C
  cont : ∀ i j, C (fun x => B x i j)
  base : B 0 = X
  put : E → Mat J K
  sym : ∀ h, GraphSym (put h)
  read : Mat J K → E
  readZero : ∀ M, off H M → read M = 0
  proj : ∀ M h, (∀ i j, i ≠ j → ¬ H i j → M i j = put h i j) → read M = h
  coord : ∀ M t, GraphSym M → read M = t → ∀ i j, i ≠ j → ¬ H i j → M i j = put t i j
  jets : ∀ p : E → Prop, N p → ∃ r : R, ¬r ≤ 0 ∧
    (∀ x, n x ≤ r → p x) ∧
    ∀ x h, n x ≤ r → n (x+h) ≤ r →
      let w := read (derivative l X (S (put h)))
      let z := n (read (B (x+h)) + -(read (B x) + w))
      z + z + z ≤ n h
  minimum : ∀ r, ¬r ≤ 0 → Extreme n (fun x => read (B x)) r
  axis : ∀ r, ¬r ≤ 0 → ∀ i j, i ≠ j → ¬H i j → ∃ t, n t + n t ≤ r ∧
    put t i j ≠ 0 ∧ ∀ a b, a ≠ b → ¬H a b → put t a b ≠ 0 →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i)
theorem single (l : List J) (H : J → J → Prop) (X : Mat J K)
    (X0 : off H X) (S : Mat J K → Param J K) (hS : IsRightInverse l H X S)
    (B : E → Mat J K) (sym : ∀ x, GraphSym (B x)) (U : Chart l H X S B R)
    (p : E → Prop) (hp : U.N p) (i j : J) (ne : i ≠ j) (ng : ¬ H i j) :
    ∃ x, p x ∧ B x i j ≠ 0 ∧ ∀ a b, a ≠ b → ¬ H a b → B x a b ≠ 0 →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  obtain ⟨r,pr,inside,err⟩ := U.jets p hp
  have third : Third U.n (fun x => U.read (B x)) r := by
    intro x h x0 xh
    have jh := err x h x0 xh
    have e : U.read (derivative l X (S (U.put h))) = h :=
      U.proj _ h (hS.right _ (U.sym h))
    rw [e] at jh
    exact jh
  have hz : U.read (B 0) = 0 := by rw [U.base]; exact U.readZero X X0
  obtain ⟨t,small,nz,one⟩ := U.axis r pr i j ne ng
  obtain ⟨x,hx,res⟩ :=
    inverseOnBall U.order U.n U.norm _ hz r third (U.minimum r pr) t small
  have e := U.coord (B x) t (sym x) res
  refine ⟨x, inside x hx, fun z => nz ((e i j ne ng).symm.trans z), ?_⟩
  intro a b ab h0 h1
  exact one a b ab h0 (fun z => h1 ((e a b ab h0).trans z))
def HasCharts (l : List J) (d : Mat J K → Nat) : Prop :=
  ∀ H : J → J → Prop, (∀ i j, H i j → H j i) →
    ∀ X, GraphSym X → off H X →
    ∀ S, IsRightInverse l H X S →
    ∃ (V W : Type) (zv : Zero V) (av : Add V) (nv : Neg V)
      (zw : Zero W) (aw : Add W) (lw : LE W) (B : V → Mat J K),
        letI := zv
        letI := av
        letI := nv
        letI := zw
        letI := aw
        letI := lw
        Nonempty (Chart l H X S B W) ∧ ∀ x, GraphSym (B x) ∧ d (B x) ≤ d X
theorem charts_step (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : I → I → Prop) (sym : ∀ i j, G i j → G j i) (T : I → Prop)
    (d : Mat (Option I) K → Nat) (build : HasCharts (lift l) d) :
    LocalStep l G T d := by
  intro X y ty hc ready offY smp
  let H := extended G (cut T y)
  have symH : ∀ i j, H i j → H j i := extended_sym G sym (cut T y)
  obtain ⟨S,hS⟩ := linear_section (lift l) (lift_nd l nd) (lift_full l full)
    X hc.1 H symH smp
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,B,⟨U⟩,b⟩ := build H symH X hc.1 offY S hS
  letI := zv
  letI := av
  letI := nv
  letI := zw
  letI := aw
  letI := lw
  have kp := keep_near l full G T X ready U.N U.C U.nh B U.cont U.base
  have miss : ¬ H (some y) none := fun h => h.2 rfl
  obtain ⟨x,hx,onY,all⟩ := single (lift l) H X offY S hS B (fun x => (b x).1)
    U (fun x => keep l G T X (B x)) kp (some y) none (by simp) miss
  refine ⟨B x, hx, (b x).1, ?_, onY, (b x).2⟩
  intro i j ne ng
  have nh : ¬ H i j := by
    intro h
    apply ng
    cases i <;> cases j <;> first | exact h | exact h.1
  apply Classical.byContradiction
  intro nz
  rcases all i j ne nh nz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ng ty
end NG.Release
end
section
namespace NG.Release
open Augment
variable {J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq J]
omit [Neg K] [Scalar K] in
theorem subSMP (l : List J) (H G : J → J → Prop) (A : Mat J K)
    (hs : RelativeSMP l H A) (sub : ∀ i j, i ≠ j → H i j → G i j) :
    RelativeSMP l G A := by
  intro Y sy py cy ty
  apply hs Y sy _ cy ty
  refine ⟨py.1,?_⟩
  intro i j h
  by_cases e : i = j
  · subst j; exact py.1 i
  · exact py.2 i j (sub i j e h)
theorem addOne (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (symG : ∀ i j, G i j → G j i)
    (d : Mat J K → Nat) (build : HasCharts l d)
    (X : Mat J K) (sym : GraphSym X) (sub : off G X) (smp : SMP l X)
    (i j : J) (ne : i ≠ j) (ok : G i j) (missing : X i j = 0) :
    ∃ B, GraphSym B ∧ off G B ∧ SMP l B ∧ d B ≤ d X ∧ B i j ≠ 0 ∧
      ∀ a b, X a b ≠ 0 → B a b ≠ 0 := by
  let H := graph X
  have hs := graph_sym X sym
  have blank : off H X := fun a b ab hn =>
    Classical.byContradiction (fun nz => hn ⟨ab,nz⟩)
  obtain ⟨S,hS⟩ := linear_section l nd full X sym H hs smp
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,B,⟨U⟩,b⟩ := build H hs X sym blank S hS
  letI := zv
  letI := av
  letI := nv
  letI := zw
  letI := aw
  letI := lw
  have stable : U.N (fun x => RelativeSMP l H (B x)) := by
    apply smp_open l full H 0 U.N U.C U.nh B U.cont
    rw [U.base]
    exact smp
  have old : U.N (fun x => ∀ a b, X a b ≠ 0 → B x a b ≠ 0) := by
    apply nearAll U.nh l full (fun x a => ∀ b, X a b ≠ 0 → B x a b ≠ 0)
    intro a
    apply nearAll U.nh l full (fun x b => X a b ≠ 0 → B x a b ≠ 0)
    intro c
    by_cases h : X a c ≠ 0
    · have w : B 0 a c ≠ 0 := by rw [U.base]; exact h
      exact U.nh.mono (U.nh.nonzero (U.cont a c) w) fun _ v _ => v
    · exact U.nh.mono U.nh.top fun _ _ k => (h k).elim
  obtain ⟨x,⟨hr,ho⟩,onIJ,all⟩ :=
    single l H X blank S hS B (fun x => (b x).1) U _
      (U.nh.inter stable old) i j ne (fun h => h.2 missing)
  refine ⟨B x, (b x).1, ?_, ?_, (b x).2, onIJ, ho⟩
  · intro a c he hn
    have no : ¬ H a c := fun h => h.2 (sub a c he hn)
    apply Classical.byContradiction
    intro nz
    rcases all a c he no nz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn ok
    · exact hn (symG _ _ ok)
  · exact subSMP l H (graph (B x)) _ hr fun a c he h => ⟨he,ho a c h.2⟩
theorem arbitrarySupergraph (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (symG : ∀ i j, G i j → G j i)
    (d : Mat J K → Nat) (build : HasCharts l d)
    (X : Mat J K) (sym : GraphSym X) (sub : off G X) (smp : SMP l X) :
    ∃ B, exactGraph G B ∧ RelativeSMP l G B ∧ d B ≤ d X := by
  have aux (s : List (J × J)) : ∃ B, GraphSym B ∧ off G B ∧ SMP l B ∧ d B ≤ d X ∧
      ∀ a b, (a,b) ∈ s → a ≠ b → G a b → B a b ≠ 0 := by
    induction s with
    | nil => exact ⟨X,sym,sub,smp,Nat.le_refl _,fun a b e => False.elim (by simp at e)⟩
    | cons e s ih =>
      obtain ⟨i,j⟩ := e
      obtain ⟨M,ms,mg,mm,md,mh⟩ := ih
      by_cases doIt : i ≠ j ∧ G i j ∧ M i j = 0
      · obtain ⟨B,bs,bg,bm,bd,onIJ,old⟩ :=
          addOne l nd full G symG d build M ms mg mm i j doIt.1 doIt.2.1 doIt.2.2
        refine ⟨B,bs,bg,bm,Nat.le_trans bd md,?_⟩
        intro a b he ne g
        rcases List.mem_cons.mp he with eq|prev
        · cases eq; exact onIJ
        · exact old a b (mh a b prev ne g)
      · refine ⟨M,ms,mg,mm,md,?_⟩
        intro a b he ne g
        rcases List.mem_cons.mp he with eq|prev
        · cases eq; exact fun z => doIt ⟨ne,g,z⟩
        · exact mh a b prev ne g
  obtain ⟨B,bs,bg,bm,bd,onAll⟩ := aux (allPairs l)
  have h (a b) (ne : a ≠ b) : B a b ≠ 0 → G a b :=
    fun nz => Classical.byContradiction (fun no => nz (bg a b ne no))
  exact ⟨B,⟨bs,fun a b ne =>
    ⟨h a b ne,onAll a b (allPairs_full l full a b) ne⟩⟩,
    subSMP l (graph B) G B bm (fun i j ne e => h i j ne e.2),bd⟩
end NG.Release
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
  [DecidableEq I]
private theorem separateOn (l : List I) (nd : l.Nodup) :
    ∃ d : I → K, ∀ i, i ∈ l → ∀ j, j ∈ l → d i = d j → i = j := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨d,hd⟩ := ih nd
    obtain ⟨c,hc⟩ := avoid (l.map d)
    have nc : ∀ i, i ∈ l → c ≠ d i :=
      fun i hi eq => hc (List.mem_map.mpr ⟨i,hi,eq.symm⟩)
    have ne : ∀ i, i ∈ l → i ≠ a := fun i hi eq => na (eq ▸ hi)
    refine ⟨fun i => if i = a then c else d i, ?_⟩
    intro i hi₀ j hj₀ he
    dsimp only at he
    rcases List.mem_cons.mp hi₀ with rfl | hi
    · rcases List.mem_cons.mp hj₀ with rfl | hj
      · rfl
      · rw [if_pos rfl, if_neg (ne j hj)] at he
        exact False.elim (nc j hj he)
    · rcases List.mem_cons.mp hj₀ with rfl | hj
      · rw [if_neg (ne i hi), if_pos rfl] at he
        exact False.elim (nc i hi he.symm)
      · rw [if_neg (ne i hi), if_neg (ne j hj)] at he
        exact hd i hi j hj he
theorem diagonalSeed (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l) :
    ∃ X : Mat I K, GraphSym X ∧ (∀ i j, i ≠ j → X i j = 0) ∧
      RelativeSMP l (fun _ _ => False) X := by
  obtain ⟨d,hd⟩ := separateOn (K := K) l nd
  let X : Mat I K := fun i j => if i = j then d i else 0
  have off : ∀ i j, i ≠ j → X i j = 0 := fun _ _ ne => if_neg ne
  have diag : ∀ i, X i i = d i := fun _ => if_pos rfl
  refine ⟨X, ?_, off, ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j; rfl
    · rw [off i j e, off j i (Ne.symm e)]
  · intro Y _ pat comm _ i j
    by_cases e : i = j
    · subst j; exact pat.1 i
    · have h := comm i j
      unfold mm at h
      rw [total_single l nd _ i (full i) (by
            intro k _ hk
            rw [off i k (Ne.symm hk), mlz]),
          total_single l nd _ j (full j) (by
            intro k _ hk
            rw [off k j hk, mrz]),
          diag, diag, mcm (Y i j) (d j)] at h
      exact Classical.byContradiction fun hy =>
        e (hd i (full i) j (full j) (mul_cancel (d i) (d j) (Y i j) hy h))
end Augment
end
section
namespace Augment
open Scalar
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def transposeM (Q : Mat I K) : Mat I K := fun i j => Q j i
def SpectralCover (l : List I) (A : Mat I K) : Prop :=
  ∀ z : I → K, (∃ i, z i ≠ 0) →
    ∃ r x, Eigen l A r x ∧ total l (fun i => x i * z i) ≠ 0
def orbitValue (n : Nat) (c : Nat → K) (r : K) : K :=
  r + total (List.range n) (fun k => c k * spow r k)
private def actRows (l : List I) (A : Mat I K) (x : I → K) : I → K :=
  fun i => mv l A i x
private theorem act_mm (l : List I) (A B : Mat I K) (x : I → K) :
    actRows l (mm l A B) x = actRows l A (actRows l B x) := by
  funext i
  exact congrFun (congrFun (mm_assoc l A B (fun j _ => x j)) i) i
private theorem act_scale (l : List I) (A : Mat I K) (a : K) (x : I → K) (i : I) :
    actRows l A (fun j => a*x j) i = a * actRows l A x i := by
  unfold actRows mv
  rw [← total_mul]
  exact total_eq l (fun _ _ => mul_swap _ _ _)
private theorem act_add (l : List I) (A B : Mat I K) (x : I → K) (i : I) :
    actRows l (addM A B) x i = actRows l A x i + actRows l B x i := by
  unfold actRows mv addM
  rw [← total_add]
  exact total_eq l (fun _ _ => mac _ _ _)
private theorem act_combo (l : List I) (m : List J) (F : J → Mat I K)
    (c : J → K) (x : I → K) (i : I) :
    actRows l (combo m F c) x i = total m (fun j => c j * actRows l (F j) x i) := by
  calc
    _ = total l (fun a => total m (fun j => c j * F j i a * x a)) := by
      exact total_eq l (fun a _ => (total_mulr m (fun j => c j * F j i a) (x a)).symm)
    _ = total m (fun j => total l (fun a => c j * F j i a * x a)) :=
      total_swap l m (fun a j => c j * F j i a * x a)
    _ = _ := by
      apply total_eq
      intro j _
      unfold actRows mv
      rw [← total_mul]
      exact total_eq l (fun _ _ => mas _ _ _)
private theorem transpose_product (l : List I) (A B : Mat I K) :
    transposeM (mm l A B) = mm l (transposeM B) (transposeM A) := by
  funext i j
  exact total_eq l (fun _ _ => mcm _ _)
private theorem conjugate_sym (l : List I) (M Q : Mat I K) (hm : GraphSym M) :
    GraphSym (mm l (mm l Q M) (transposeM Q)) := by
  have ht : transposeM M = M := funext (fun i => funext (fun j => hm j i))
  have h : transposeM (mm l (mm l Q M) (transposeM Q)) =
      mm l (mm l Q M) (transposeM Q) := by
    rw [transpose_product, transpose_product, ht, mm_assoc]
    rfl
  intro i j
  exact congrFun (congrFun h j) i
private theorem pair_transpose (l : List I) (Q : Mat I K) (x y : I → K) :
    total l (fun i => actRows l Q x i * y i) =
      total l (fun i => x i * actRows l (transposeM Q) y i) := by
  calc
    _ = total l (fun i => total l (fun j => (Q i j * x j) * y i)) := by
      exact total_eq l (fun i _ => (total_mulr l (fun j => Q i j * x j) (y i)).symm)
    _ = total l (fun j => total l (fun i => (Q i j * x j) * y i)) :=
      total_swap l l (fun i j => (Q i j * x j) * y i)
    _ = _ := by
      apply total_eq
      intro j _
      unfold actRows mv transposeM
      rw [← total_mul]
      apply total_eq
      intro i _
      rw [mcm (Q i j) (x j), mas]
private theorem eigen_pair (l : List I) (Y : Mat I K) (hy : GraphSym Y)
    (x y : I → K) (r s : K) (ex : Eigen l Y r x) (ey : Eigen l Y s y)
    (nzpair : total l (fun i => x i * y i) ≠ 0) : r = s := by
  have h := pair_transpose l Y x y
  have e : transposeM Y = Y := funext (fun i => funext (fun j => hy j i))
  have ex' : actRows l Y x = fun i => r * x i := funext ex
  have ey' : actRows l Y y = fun i => s * y i := funext ey
  rw [e, ex', ey'] at h
  apply mul_cancel _ _ _ nzpair
  rw [← total_mul, ← total_mul]
  calc
    _ = total l (fun i => r * x i * y i) :=
      total_eq l (fun _ _ => (mas _ _ _).symm)
    _ = total l (fun i => x i * (s*y i)) := h
    _ = _ := total_eq l (fun _ _ => mul_swap _ _ _)
variable [DecidableEq I]
def Orthogonal (l : List I) (Q : Mat I K) : Prop :=
  mm l (transposeM Q) Q = mpow l Q 0 ∧ mm l Q (transposeM Q) = mpow l Q 0
def orbit (l : List I) (A Q : Mat I K) (c : Nat → K) : Mat I K :=
  mm l (mm l Q (addM A (combo (List.range l.length) (mpow l A) c))) (transposeM Q)
private theorem act_one (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (x : I → K) : actRows l (mpow l A 0) x = x := by
  funext i
  unfold actRows mv
  rw [total_single l nd _ i (full i)]
  · simp [mpow, mlo]
  · intro j _ ne
    simp [mpow, ne.symm, mlz]
private theorem eigen_power (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (r : K) (x : I → K) (hx : Eigen l A r x)
    (k : Nat) : actRows l (mpow l A k) x = fun i => spow r k * x i := by
  induction k with
  | zero =>
    rw [act_one l nd full]
    funext i
    exact (mlo _).symm
  | succ k ih =>
    rw [mpow, act_mm, ih]
    funext i
    rw [act_scale]
    change spow r k * mv l A i x = (r * spow r k) * x i
    rw [hx i, mul_swap, mas]
private theorem eigen_poly (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (c : Nat → K) (r : K) (x : I → K) (hx : Eigen l A r x) :
    actRows l (addM A (combo (List.range l.length) (mpow l A) c)) x =
      fun i => orbitValue l.length c r * x i := by
  funext i
  rw [act_add, act_combo]
  unfold orbitValue
  rw [mac, ← total_mulr]
  have e : actRows l A x i = r * x i := hx i
  rw [e]
  apply congrArg
  apply total_eq
  intro k _
  rw [eigen_power l nd full A r x hx k, mas]
private theorem invert_nonzero (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A B Q : Mat I K) (inv : mm l A B = mpow l Q 0)
    (x : I → K) (hx : ∃ i, x i ≠ 0) : ∃ i, actRows l B x i ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  apply Classical.byContradiction
  intro bad
  have h : actRows l A (actRows l B x) = x := by
    rw [← act_mm, inv, act_one l nd full]
  apply hi
  rw [← congrFun h i]
  apply total_zero
  intro j _
  have e : actRows l B x j = 0 := Classical.byContradiction (fun he => bad ⟨j, he⟩)
  rw [e, mrz]
theorem orbit_sym (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (Q : Mat I K) (c : Nat → K) :
    GraphSym (orbit l A Q c) := by
  apply conjugate_sym
  intro i j
  unfold addM combo
  rw [ha i j]
  apply congrArg
  apply total_eq
  intro k _
  rw [sym_pow l nd full A ha k i j]
private theorem push_eigen (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (r : K) (x : I → K) (hx : Eigen l A r x) :
    Eigen l (orbit l A Q c) (orbitValue l.length c r) (actRows l Q x) := by
  intro i
  change actRows l (orbit l A Q c) (actRows l Q x) i = _
  rw [orbit, act_mm, act_mm, ← act_mm l (transposeM Q) Q, hQ.1,
    act_one l nd full, eigen_poly l nd full A c r x hx, act_scale]
theorem orbit_root_iff (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) (s : K) :
    Root l (orbit l A Q c) s ↔ ∃ r, Root l A r ∧ orbitValue l.length c r = s := by
  constructor
  · rintro ⟨y, ey, ny⟩
    have nz' := invert_nonzero l nd full Q (transposeM Q) Q hQ.2 y ny
    obtain ⟨r, x, hx, pair⟩ := cover _ nz'
    have nx : ∃ i, x i ≠ 0 := by
      apply Classical.byContradiction
      intro bad
      apply pair
      apply total_zero
      intro i _
      have e : x i = 0 := Classical.byContradiction (fun he => bad ⟨i, he⟩)
      rw [e, mlz]
    refine ⟨r, ⟨x, hx, nx⟩, ?_⟩
    apply eigen_pair l _ (orbit_sym l nd full A ha Q c) _ y _ s
      (push_eigen l nd full A Q hQ c r x hx) ey
    rw [pair_transpose]
    exact pair
  · rintro ⟨r, ⟨x, hx, nx⟩, eq⟩
    rw [← eq]
    exact ⟨actRows l Q x, push_eigen l nd full A Q hQ c r x hx,
      invert_nonzero l nd full (transposeM Q) Q Q hQ.1 x nx⟩
private theorem compress {α : Type} (d : Nat) (u : Nat → α) :
    ∃ e, e ≤ d ∧ ∃ f : Nat → α,
      (∀ i, i < e → ∀ j, j < e → i ≠ j → f i ≠ f j) ∧
      ∀ s, (∃ i, i < d ∧ u i = s) ↔ (∃ i, i < e ∧ f i = s) := by
  induction d with
  | zero =>
    exact ⟨0, Nat.le_refl _, u, fun _ h => False.elim (by omega), fun _ => Iff.rfl⟩
  | succ d ih =>
    obtain ⟨e, bound, f, sep, image⟩ := ih
    by_cases seen : ∃ i, i < e ∧ f i = u d
    · refine ⟨e, by omega, f, sep, ?_⟩
      intro s
      constructor
      · rintro ⟨i, hi, eq⟩
        by_cases same : i = d
        · subst i
          rw [← eq]
          exact seen
        · exact (image s).mp ⟨i, by omega, eq⟩
      · intro present
        obtain ⟨i, hi, eq⟩ := (image s).mpr present
        exact ⟨i, by omega, eq⟩
    · let g (i : Nat) := if i = e then u d else f i
      have fresh : ∀ i, i < e → f i ≠ u d := fun i hi h => seen ⟨i, hi, h⟩
      refine ⟨e+1, by omega, g, ?_, ?_⟩
      · intro i hi j hj ne
        unfold g
        split <;> split
        · omega
        · exact (fresh j (by omega)).symm
        · exact fresh i (by omega)
        · exact sep _ (by omega) _ (by omega) ne
      · intro s
        constructor
        · rintro ⟨i, hi, eq⟩
          by_cases same : i = d
          · subst i
            exact ⟨e, by omega, (show g e = u d by simp [g]).trans eq⟩
          · obtain ⟨j, hj, val⟩ := (image s).mp ⟨i, by omega, eq⟩
            exact ⟨j, by omega, (show g j = f j from if_neg (by omega)).trans val⟩
        · rintro ⟨i, hi, eq⟩
          unfold g at eq
          split at eq
          · exact ⟨d, by omega, eq⟩
          · obtain ⟨j, hj, val⟩ := (image s).mpr ⟨i, by omega, eq⟩
            exact ⟨j, by omega, val⟩
theorem orbit_counts (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (d : Nat) (hc : Counts l A d) :
    ∃ e, e ≤ d ∧ Counts l (orbit l A Q c) e := by
  obtain ⟨ev, _, listed⟩ := hc
  obtain ⟨e, le, f, sep, image⟩ :=
    compress d (fun i => orbitValue l.length c (ev i))
  refine ⟨e, le, f, sep, ?_⟩
  intro s
  rw [orbit_root_iff l nd full A ha cover Q hQ c s, ← image s]
  constructor
  · rintro ⟨r, hr, eq⟩
    obtain ⟨i, hi, val⟩ := (listed r).mp hr
    exact ⟨i, hi, (congrArg (orbitValue l.length c) val).trans eq⟩
  · rintro ⟨i, hi, val⟩
    exact ⟨ev i, (listed _).mpr ⟨i, hi, rfl⟩, val⟩
theorem orbit_counts_equal (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (d : Nat) (hc : Counts l A d)
    (sep : ∀ r s, Root l A r → Root l A s →
      orbitValue l.length c r = orbitValue l.length c s → r = s) :
    Counts l (orbit l A Q c) d := by
  obtain ⟨ev, dist, listed⟩ := hc
  have valid : ∀ i, i < d → Root l A (ev i) := fun i hi => (listed _).mpr ⟨i, hi, rfl⟩
  refine ⟨fun i => orbitValue l.length c (ev i), ?_, ?_⟩
  · intro i hi j hj ne eq
    exact dist i hi j hj ne (sep _ _ (valid _ hi) (valid _ hj) eq)
  · intro s
    rw [orbit_root_iff l nd full A ha cover Q hQ c s]
    constructor
    · rintro ⟨r, hr, eq⟩
      obtain ⟨i, hi, val⟩ := (listed r).mp hr
      exact ⟨i, hi, (congrArg (orbitValue l.length c) val).trans eq⟩
    · rintro ⟨i, hi, val⟩
      exact ⟨ev i, valid _ hi, val⟩
private theorem prefix_bound (n m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < n → f i < m)
    (inj : ∀ i, i < n → ∀ j, j < n → i ≠ j → f i ≠ f j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have hm := bound 0 (by omega)
    let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1)-1
    have nz : ∀ i, i < n → f (i+1) ≠ f 0 :=
      fun i hi => inj (i+1) (by omega) 0 (by omega) (by omega)
    have smaller : n ≤ m-1 := by
      apply ih (m-1) g
      · intro i hi
        have e := bound (i+1) (by omega)
        have h := nz i hi
        unfold g
        split <;> omega
      · intro i hi j hj ne
        have ni := nz i hi
        have nj := nz j hj
        have h := inj (i+1) (by omega) (j+1) (by omega) (by omega)
        unfold g
        split <;> split <;> omega
    omega
theorem orbit_counts_le (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (d e : Nat) (hc : Counts l A d) (hy : Counts l (orbit l A Q c) e) : e ≤ d := by
  obtain ⟨u, _, old⟩ := hc
  obtain ⟨v, distinct, new⟩ := hy
  have select : ∀ i, ∃ j, i < e → j < d ∧ orbitValue l.length c (u j) = v i := by
    intro i
    by_cases hi : i < e
    · have h := (new (v i)).mpr ⟨i, hi, rfl⟩
      obtain ⟨r, hr, val⟩ := (orbit_root_iff l nd full A ha cover Q hQ c _).mp h
      obtain ⟨j, hj, eq⟩ := (old r).mp hr
      exact ⟨j, fun _ => ⟨hj, (congrArg (orbitValue l.length c) eq).trans val⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  let idx := fun i => Classical.choose (select i)
  have spec : ∀ i, i < e → idx i < d ∧ orbitValue l.length c (u (idx i)) = v i :=
    fun i => Classical.choose_spec (select i)
  refine prefix_bound e d idx (fun i hi => (spec i hi).1) ?_
  intro i hi j hj ne same
  apply distinct i hi j hj ne
  rw [← (spec i hi).2, ← (spec j hj).2, same]
theorem orbit_cover (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) :
    SpectralCover l (orbit l A Q c) := by
  intro y ny
  have nz' := invert_nonzero l nd full Q (transposeM Q) Q hQ.2 y ny
  obtain ⟨r, x, hx, pair⟩ := cover _ nz'
  refine ⟨orbitValue l.length c r, actRows l Q x,
    push_eigen l nd full A Q hQ c r x hx, ?_⟩
  rw [pair_transpose]
  exact pair
omit [DecidableEq I] in
theorem cover_D (l : List I) (A : Mat I K) (cover : SpectralCover l A) (s : K) :
    SpectralCover (lift l) (D A s) := by
  intro y ny
  by_cases hn : y none ≠ 0
  · let x : Option I → K
      | none => 1
      | some _ => 0
    refine ⟨s, x, ?_, ?_⟩
    · intro a
      unfold mv
      rw [split_total]
      cases a with
      | none =>
        change s * 1 + total l (fun _ => (0 : K) * 0) = s * 1
        rw [total_zero l _ (fun _ _ => mrz _), arz]
      | some i =>
        change 0 * (1 : K) + total l (fun j => A i j * 0) = s * 0
        rw [total_zero l _ (fun _ _ => mrz _), mlz, arz, mrz]
    · rw [split_total]
      change 1 * y none + total l (fun i => 0 * y (some i)) ≠ 0
      rw [total_zero l _ (fun _ _ => mlz _), arz, mlo]
      exact hn
  · have old : ∃ i, y (some i) ≠ 0 := by
      obtain ⟨a, ha⟩ := ny
      cases a with
      | none => exact False.elim (hn ha)
      | some i => exact ⟨i, ha⟩
    obtain ⟨r, x, hx, pair⟩ := cover (fun i => y (some i)) old
    let z : Option I → K
      | none => 0
      | some i => x i
    refine ⟨r, z, ?_, ?_⟩
    · intro a
      unfold mv
      rw [split_total]
      cases a with
      | none =>
        change s * 0 + total l (fun i => 0 * x i) = r * 0
        rw [total_zero l _ (fun _ _ => mlz _), arz, mrz, mrz]
      | some i =>
        change 0 * (0 : K) + total l (fun j => A i j * x j) = r * x i
        rw [mrz, alz]
        exact hx i
    · rw [split_total]
      change 0 * y none + total l (fun i => x i * y (some i)) ≠ 0
      rw [mlz, alz]
      exact pair
private theorem orbit_identity_l (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A B : Mat I K) : mm l (mpow l A 0) B = B := by
  funext i j
  exact congrFun (act_one l nd full A (fun k => B k j)) i
omit [Neg K] [Scalar K] in
private theorem transpose_identity (l : List I) (A : Mat I K) :
    transposeM (mpow l A 0) = mpow l A 0 := by
  funext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [transposeM, mpow, h, Ne.symm h]
theorem orthogonal_identity (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) : Orthogonal l (mpow l A 0) := by
  unfold Orthogonal
  rw [transpose_identity, orbit_identity_l l nd full]
  exact ⟨rfl, rfl⟩
theorem orbit_at_zero (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) : orbit l A (mpow l A 0) (fun _ => 0) = A := by
  have hz : addM A (combo (List.range l.length) (mpow l A) (fun _ => 0)) = A := by
    funext i j
    unfold addM combo
    rw [total_zero _ _ (fun _ _ => mlz _), arz]
  rw [orbit, hz, transpose_identity, orbit_identity_l l nd full]
  funext i j
  exact unit_mv l nd A i j (full j)
theorem orbit_bound (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (count : Mat I K → Nat) (actual : ∀ X, GraphSym X → Counts l X (count X))
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) :
    GraphSym (orbit l A Q c) ∧ count (orbit l A Q c) ≤ count A := by
  have sy := orbit_sym l nd full A ha Q c
  exact ⟨sy, orbit_counts_le l nd full A ha cover Q hQ c _ _
    (actual A ha) (actual _ sy)⟩
end Augment
end
section
namespace NG.Release
open Augment
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I] [DecidableEq J]
def OrbitCharts (l : List J) (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K]
    [Scalar K] : Prop :=
  ∀ H : J → J → Prop, (∀ i j, H i j → H j i) →
    ∀ X : Mat J K, GraphSym X → off H X →
    ∀ S, IsRightInverse l H X S →
    ∃ (V W : Type) (zv : Zero V) (av : Add V) (nv : Neg V)
      (zw : Zero W) (aw : Add W) (lw : LE W)
      (Q : V → Mat J K) (c : V → Nat → K),
      letI := zv
      letI := av
      letI := nv
      letI := zw
      letI := aw
      letI := lw
      Nonempty (Chart l H X S (fun x => orbit l X (Q x) (c x)) W) ∧
        ∀ x, Orthogonal l (Q x)
theorem charts_of_orbit (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (d : Mat J K → Nat) (actual : ∀ X, GraphSym X → Counts l X (d X))
    (spectral : ∀ X : Mat J K, GraphSym X → SpectralCover l X)
    (smooth : OrbitCharts l K) : HasCharts l d := by
  intro H symH X sym blank S right
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,Q,c,chart,orth⟩ := smooth H symH X sym blank S right
  exact ⟨V,W,zv,av,nv,zw,aw,lw,fun x => orbit l X (Q x) (c x),chart,
    fun x => orbit_bound l nd full d actual X sym (spectral X sym) (Q x) (orth x) (c x)⟩
def Valid (l : List J) (G : J → J → Prop) (X : Mat J K) :=
  exactGraph G X ∧ RelativeSMP l G X
def Infimum (l : List J) (G : J → J → Prop) (d : Mat J K → Nat) (q : Nat) :=
  (∀ X, Valid l G X → q ≤ d X) ∧
  ∀ a, (∀ X, Valid l G X → a ≤ d X) → a ≤ q
theorem existsValid (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (sym : ∀ i j, G i j → G j i)
    (d : Mat J K → Nat) (build : HasCharts l d) :
    ∃ X : Mat J K, Valid l G X := by
  obtain ⟨A,sa,zero,sm⟩ := diagonalSeed (K := K) l nd full
  have h : SMP l A := subSMP l _ _ A sm (fun _ _ _ e => False.elim e)
  obtain ⟨B,hb,sb,_⟩ :=
    arbitrarySupergraph l nd full G sym d build A sa (fun i j ne _ => zero i j ne) h
  exact ⟨B,hb,sb⟩
omit [Neg K] [Scalar K] in
theorem attains (l : List J) (G : J → J → Prop) (d : Mat J K → Nat)
    (q : Nat) (h : Infimum l G d q) :
    ∃ X, Valid l G X ∧ d X = q := by
  apply Classical.byContradiction
  intro no
  have b : q+1 ≤ q := by
    apply h.2
    intro X hx
    have a := h.1 X hx
    have ne : d X ≠ q := fun e => no ⟨X,hx,e⟩
    omega
  omega
theorem comparison (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (G : I → I → Prop) (d : Mat I K → Nat) (actual : ∀ X, GraphSym X → Counts l X (d X))
    (q qM : Nat) (lower : ∀ X, exactGraph G X → q ≤ d X) (h : Infimum l G d qM) :
    q + (m - qM) ≤ m := by
  obtain ⟨X,hx,rfl⟩ := attains l G d qM h
  have a := lower X hx.1
  have b := count_le l m u pos X hx.1.1 _ (actual X hx.1.1)
  omega
theorem H3_of_orbit (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (G : I → I → Prop) (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬ G i i)
    (T : I → Prop)
    (d : Mat I K → Nat) (actual : ∀ X, GraphSym X → Counts l X (d X))
    (dB : Mat (Option I) K → Nat)
    (actualB : ∀ X, GraphSym X → Counts (lift l) X (dB X))
    (evalB : ∀ X c, GraphSym X → Counts (lift l) X c → dB X = c)
    (spectral : ∀ X : Mat (Option I) K, GraphSym X → SpectralCover (lift l) X)
    (smooth : OrbitCharts (lift l) K)
    (a b : Nat) (ha : Infimum l G d a)
    (hb : Infimum (lift l) (extended G T) dB b) :
    m - a ≤ m + 1 - b ∧
    (m - a = m + 1 - b → ∀ t : Nat, ∀ g : Fin t → Option I,
      (∀ i j, g i = g j → i = j) →
      (∀ i, extended G T none (g i) ∧
        ∃ w, extended G T none w ∧ extended G T (g i) w) → t ≤ m + 1 - b) := by
  obtain ⟨A,⟨hA,sm⟩,rfl⟩ := attains l G d a ha
  have build := charts_of_orbit (lift l) (lift_nd l u.nd) (lift_full l u.full)
    dB actualB spectral smooth
  have step := charts_step l u.nd u.full G sym T dB build
  exact vertexLaw l m u pos G loopless T A (d A) ⟨hA,sm,actual A hA.1⟩
    dB evalB step b (fun B g r => hb.1 B ⟨g,r⟩)
end NG.Release
end
section
namespace Augment
open Scalar
variable {E J K : Type} [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
structure JetLaws (Jet : (E → K) → (E → K) → Prop) : Prop where
  const : ∀ c : K, Jet (fun _ => c) (fun _ => 0)
  add : ∀ {f g df dg : E → K}, Jet f df → Jet g dg →
    Jet (fun x => f x + g x) (fun h => df h + dg h)
  mul : ∀ {f g df dg : E → K}, Jet f df → Jet g dg →
    Jet (fun x => f x * g x) (fun h => df h * g 0 + f 0 * dg h)
omit [One K] [Neg K] [Scalar K] in
theorem jet_total {Jet : (E → K) → (E → K) → Prop} (laws : JetLaws Jet)
    (l : List J) (f df : J → E → K) (step : ∀ i, Jet (f i) (df i)) :
    Jet (fun x => total l (fun i => f i x)) (fun h => total l (fun i => df i h)) := by
  induction l with
  | nil => exact laws.const 0
  | cons i l ih => exact laws.add (step i) ih
theorem jet_mm {Jet : (E → K) → (E → K) → Prop} (laws : JetLaws Jet)
    (l : List J) (A dA B dB : E → Mat J K)
    (ha : ∀ i j, Jet (fun x => A x i j) (fun h => dA h i j))
    (hb : ∀ i j, Jet (fun x => B x i j) (fun h => dB h i j)) :
    ∀ i j, Jet (fun x => mm l (A x) (B x) i j)
      (fun h => addM (mm l (dA h) (B 0)) (mm l (A 0) (dB h)) i j) := by
  intro i j
  have d := jet_total laws l
    (fun k x => A x i k * B x k j)
    (fun k h => dA h i k * B 0 k j + A 0 i k * dB h k j)
    (fun k => laws.mul (ha i k) (hb k j))
  have eq :
      (fun h => total l (fun k => dA h i k * B 0 k j + A 0 i k * dB h k j)) =
      (fun h => addM (mm l (dA h) (B 0)) (mm l (A 0) (dB h)) i j) := by
    funext h
    exact total_add l (fun k => dA h i k * B 0 k j) (fun k => A 0 i k * dB h k j)
  rw [eq] at d
  exact d
theorem jet_skew_term (l : List J) (X Z : Mat J K) (hz : Skew Z) (i j : J) :
    mm l X (transposeM Z) i j = -(mm l X Z i j) := by
  unfold mm
  rw [← total_neg]
  apply total_eq
  intro k _
  unfold transposeM
  rw [hz j k, mnr]
variable [DecidableEq J]
theorem jet_id_left (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (X Y : Mat J K) : mm l (mpow l X 0) Y = Y := by
  funext i j
  unfold mm
  rw [total_single l nd _ i (full i)]
  · simp [mpow,mlo]
  · intro u _ ne
    simp [mpow,ne.symm,mlz]
theorem jet_id_right (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (X Y : Mat J K) : mm l Y (mpow l X 0) = Y := by
  funext i j
  exact unit_mv l nd Y i j (full j)
omit [Neg K] [Scalar K] in
theorem jet_id_transpose (l : List J) (X : Mat J K) :
    transposeM (mpow l X 0) = mpow l X 0 := by
  funext i j
  unfold transposeM
  by_cases e : i = j
  · subst i; rfl
  · simp [mpow,e,Ne.symm e]
theorem jet_poly_zero (l : List J) (X : Mat J K) (p : Nat → K)
    (h : ∀ k, p k = 0) :
    addM X (combo (List.range l.length) (mpow l X) p) = X := by
  funext i j
  unfold addM combo
  rw [total_zero,arz]
  intro k _
  rw [h, mlz]
theorem orbit_jet_zero (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (X Q : Mat J K) (p : Nat → K) (q0 : Q = mpow l X 0) (p0 : ∀ k, p k = 0) :
    orbit l X Q p = X := by
  unfold orbit
  rw [jet_poly_zero _ _ _ p0,q0,jet_id_transpose,jet_id_left l nd full,jet_id_right l nd full]
theorem jet_poly {Jet : (E → K) → (E → K) → Prop} (laws : JetLaws Jet)
    (l : List J) (X : Mat J K) (P : E → Param J K)
    (dp : ∀ k, Jet (fun x => (P x).2 k) (fun h => (P h).2 k)) :
    ∀ i j, Jet (fun x => addM X (combo (List.range l.length) (mpow l X) (P x).2) i j)
      (fun h => combo (List.range l.length) (mpow l X) (P h).2 i j) := by
  intro i j
  have line (k : Nat) :
      Jet (fun x => (P x).2 k * mpow l X k i j)
        (fun h => (P h).2 k * mpow l X k i j) := by
    have d := laws.mul (dp k) (laws.const (mpow l X k i j))
    simp only [mrz,arz] at d
    exact d
  have h := jet_total laws (List.range l.length)
    (fun k x => (P x).2 k * mpow l X k i j)
    (fun k x => (P x).2 k * mpow l X k i j) line
  have d := laws.add (laws.const (X i j)) h
  simp only [alz] at d
  exact d
theorem orbit_jet (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l) (X : Mat J K)
    (Jet : (E → K) → (E → K) → Prop) (laws : JetLaws Jet)
    (P : E → Param J K) (p0 : ∀ k, (P 0).2 k = 0)
    (dp : ∀ k, Jet (fun x => (P x).2 k) (fun h => (P h).2 k))
    (Q : E → Mat J K) (q0 : Q 0 = mpow l X 0)
    (dq : ∀ i j, Jet (fun x => Q x i j) (fun h => (P h).1.val i j)) :
    ∀ i j, Jet (fun x => orbit l X (Q x) (P x).2 i j)
      (fun h => derivative l X (P h) i j) := by
  let Z := fun h => (P h).1.val
  let C := fun h => combo (List.range l.length) (mpow l X) (P h).2
  let B := fun h => addM X (C h)
  have b0 : B 0 = X := jet_poly_zero l X (P 0).2 p0
  have db := jet_poly laws l X P dp
  have left := jet_mm laws l Q Z B C dq db
  let A := fun x => mm l (Q x) (B x)
  let dA := fun h => addM (mm l (Z h) (B 0)) (mm l (Q 0) (C h))
  have da0 : A 0 = X := by
    unfold A
    rw [q0,b0,jet_id_left l nd full]
  have tp : ∀ i j, Jet (fun x => transposeM (Q x) i j) (fun h => transposeM (Z h) i j) :=
    fun i j => dq j i
  have d := jet_mm laws l A dA (fun x => transposeM (Q x)) (fun h => transposeM (Z h)) left tp
  intro i j
  have e :
      (fun h => addM (mm l (dA h) (transposeM (Q 0)))
        (mm l (A 0) (transposeM (Z h))) i j) =
      (fun h => derivative l X (P h) i j) := by
    funext h
    unfold dA
    rw [da0,b0,q0,jet_id_transpose,jet_id_left l nd full,jet_id_right l nd full]
    change (mm l (Z h) X i j + C h i j) + mm l X (transposeM (Z h)) i j =
      (mm l (Z h) X i j + -(mm l X (Z h) i j)) + C h i j
    rw [jet_skew_term l X (Z h) (P h).1.property,aas,acm (C h i j),← aas]
  rw [← e]
  exact d i j
end Augment
end
section
namespace NG.Release
open Augment NG.Local
variable {J K E R : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq J] [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R]
structure Calculus (l : List J) (H : J → J → Prop) (K E R : Type)
    [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
    [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R] where
  n : E → R
  order : Radii R
  norm : NormLaws n
  N : (E → Prop) → Prop
  C : (E → K) → Prop
  nh : NearLaws 0 N C
  put : E → Mat J K
  sym : ∀ h, GraphSym (put h)
  read : Mat J K → E
  readZero : ∀ M, off H M → read M = 0
  proj : ∀ M h, (∀ i j, i ≠ j → ¬ H i j → M i j = put h i j) → read M = h
  coord : ∀ M t, GraphSym M → read M = t → ∀ i j, i ≠ j → ¬ H i j → M i j = put t i j
  axis : ∀ r, ¬r ≤ 0 → ∀ i j, i ≠ j → ¬H i j → ∃ t, n t + n t ≤ r ∧
    put t i j ≠ 0 ∧ ∀ a b, a ≠ b → ¬H a b → put t a b ≠ 0 →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i)
  op : E → K → E → E
  origin : op 0 1 0 = 0
  section_lin : ∀ x c y, put (op x c y) = matrixMix (put x) c (put y)
  Jet : (E → K) → (E → K) → Prop
  laws : JetLaws Jet
  lin : ∀ f, Linear op f → Jet f f
  continuous : ∀ f g, Jet f g → C f
  planeRotation : ∀ A : E → {M : Mat J K // Skew M},
    (∀ i j, Linear op (fun x => (A x).val i j)) →
    ∃ Q : E → Mat J K, (∀ x, Orthogonal l (Q x)) ∧
      (∀ X : Mat J K, Q 0 = mpow l X 0) ∧
      ∀ i j, Jet (fun x => Q x i j) (fun x => (A x).val i j)
  approximation : ∀ B D : E → Mat J K,
    (∀ i j, Jet (fun x => B x i j) (fun x => D x i j)) →
    ∀ p : E → Prop, N p → ∃ r : R, ¬r ≤ 0 ∧
      (∀ x, n x ≤ r → p x) ∧
      ∀ x h, n x ≤ r → n (x+h) ≤ r →
        let z := n (read (B (x+h)) + -(read (B x) + read (D h)))
        z + z + z ≤ n h
  extreme : ∀ B D : E → Mat J K,
    (∀ i j, Jet (fun x => B x i j) (fun x => D x i j)) →
    ∀ r, ¬r ≤ 0 → Extreme n (fun x => read (B x)) r
def Coordinates (l : List J) (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K]
    [Scalar K] :=
  ∀ H : J → J → Prop, (∀ i j, H i j → H j i) →
    ∃ (V W : Type) (zv : Zero V) (av : Add V) (nv : Neg V)
      (zw : Zero W) (aw : Add W) (lw : LE W),
      letI := zv
      letI := av
      letI := nv
      letI := zw
      letI := aw
      letI := lw
      Nonempty (Calculus l H K V W)
theorem orbitCharts (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (space : Coordinates l K) : OrbitCharts l K := by
  intro H symH X sym blank S right
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,⟨U⟩⟩ := space H symH
  letI := zv
  letI := av
  letI := nv
  letI := zw
  letI := aw
  letI := lw
  let P := fun x => S (U.put x)
  have lm (x c y) : P (U.op x c y) = mix (P x) c (P y) := by
    dsimp only [P]
    rw [U.section_lin, right.linear]
  have ks (i j : J) : Linear U.op (fun x => (P x).1.val i j) := by
    intro x c y
    dsimp only
    rw [lm]
    rfl
  have coeff (k : Nat) : Linear U.op (fun x => (P x).2 k) := by
    intro x c y
    dsimp only
    rw [lm]
    rfl
  have p0 (k : Nat) : (P 0).2 k = 0 := by
    have h : (P (U.op 0 1 0)).2 k = (P 0).2 k + 1 * (P 0).2 k := coeff k 0 1 0
    rw [U.origin, mlo] at h
    exact add_cancel _ _ 0 (h.symm.trans (Scalar.arz _).symm)
  obtain ⟨Q,orth,q0,dq⟩ := U.planeRotation (fun x => (P x).1) ks
  let B := fun x => orbit l X (Q x) (P x).2
  let L := fun x => derivative l X (P x)
  have dB : ∀ i j, U.Jet (fun x => B x i j) (fun h => L h i j) :=
    orbit_jet l nd full X U.Jet U.laws P p0 (fun k => U.lin _ (coeff k)) Q (q0 X) dq
  have b0 : B 0 = X := by
    dsimp only [B]
    rw [q0 X, show (P 0).2 = (fun _ => 0) from funext p0, orbit_at_zero l nd full]
  refine ⟨V,W,zv,av,nv,zw,aw,lw,Q,fun x => (P x).2,?_,orth⟩
  exact ⟨{
    n := U.n, order := U.order, norm := U.norm, N := U.N, C := U.C,
    nh := U.nh, cont := fun i j => U.continuous _ _ (dB i j), base := b0,
    put := U.put, sym := U.sym, read := U.read, readZero := U.readZero, proj := U.proj,
    coord := U.coord, jets := U.approximation B L dB,
    minimum := U.extreme B L dB, axis := U.axis }⟩
end NG.Release
end
section
namespace Augment
private theorem listIndices {I : Type} (l : List I) (nd : l.Nodup) (default : I) :
    ∃ ni : Nat → I,
      (∀ a, a ∈ l ↔ ∃ i, i < l.length ∧ ni i = a) ∧
      (∀ i, i < l.length → ∀ j, j < l.length → ni i = ni j → i = j) := by
  induction l with
  | nil => exact ⟨fun _ => default, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨p, image, inj⟩ := ih nd'
    let f : Nat → I
      | 0 => a
      | i+1 => p i
    have ne : ∀ i, i < l.length → p i ≠ a :=
      fun i hi eq => fresh ((image a).mpr ⟨i, hi, eq⟩)
    refine ⟨f, ?_, ?_⟩
    · intro b
      rw [List.mem_cons, List.length_cons]
      constructor
      · rintro (eq | mem)
        · exact ⟨0, by omega, eq.symm⟩
        · obtain ⟨i, hi, val⟩ := (image b).mp mem
          exact ⟨i+1, by omega, val⟩
      · rintro ⟨i, hi, val⟩
        cases i with
        | zero => exact Or.inl val.symm
        | succ i => exact Or.inr ((image b).mpr ⟨i, by omega, val⟩)
    · intro i hi j hj eq
      rw [List.length_cons] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim (ne j (by omega) eq.symm)
      | succ i =>
        cases j with
        | zero => exact False.elim (ne i (by omega) eq)
        | succ j => exact congrArg Nat.succ (inj i (by omega) j (by omega) eq)
private theorem finiteInj (n m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < n → f i < m)
    (inj : ∀ i, i < n → ∀ j, j < n → i ≠ j → f i ≠ f j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have hm := bound 0 (by omega)
    let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1)-1
    have nz : ∀ i, i < n → f (i+1) ≠ f 0 :=
      fun i hi => inj (i+1) (by omega) 0 (by omega) (by omega)
    have smaller : n ≤ m-1 := by
      apply ih (m-1) g
      · intro i hi
        have e := bound (i+1) (by omega)
        have h := nz i hi
        unfold g
        split <;> omega
      · intro i hi j hj ne
        have ni := nz i hi
        have nj := nz j hj
        have h := inj (i+1) (by omega) (j+1) (by omega) (by omega)
        unfold g
        split <;> split <;> omega
    omega
variable {I K : Type} [Zero K] [Add K] [Mul K]
private theorem counts_compare (l : List I) (A : Mat I K) (d e : Nat)
    (hd : Counts l A d) (he : Counts l A e) : d ≤ e := by
  obtain ⟨u, du, lu⟩ := hd
  obtain ⟨v, _, lv⟩ := he
  have matchAt : ∀ i, ∃ j, i < d → j < e ∧ v j = u i := by
    intro i
    by_cases hi : i < d
    · obtain ⟨j, hj⟩ := (lv (u i)).mp ((lu _).mpr ⟨i, hi, rfl⟩)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  let f := fun i => Classical.choose (matchAt i)
  have spec : ∀ i, i < d → f i < e ∧ v (f i) = u i :=
    fun i => Classical.choose_spec (matchAt i)
  refine finiteInj d e f (fun i hi => (spec i hi).1) ?_
  intro i hi j hj ne eq
  apply du i hi j hj ne
  rw [← (spec i hi).2, ← (spec j hj).2, eq]
theorem counts_unique (l : List I) (A : Mat I K) (d e : Nat)
    (hd : Counts l A d) (he : Counts l A e) : d = e :=
  Nat.le_antisymm (counts_compare l A d e hd he) (counts_compare l A e d he hd)
noncomputable def rootNumber (l : List I) (A : Mat I K) : Nat := by
  classical
  exact if h : ∃ d, Counts l A d then Classical.choose h else 0
theorem rootNumber_eq (l : List I) (A : Mat I K) (d : Nat)
    (hd : Counts l A d) : rootNumber l A = d := by
  have h : ∃ e, Counts l A e := ⟨d, hd⟩
  unfold rootNumber
  rw [dif_pos h]
  exact counts_unique l A _ _ (Classical.choose_spec h) hd
private theorem growRoots (l : List I) (A : Mat I K) (m : Nat)
    (bad : ¬ ∃ d, d ≤ m ∧ Counts l A d) :
    ∀ d, d ≤ m+1 → ∃ ev : Nat → K,
      (∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j) ∧
      (∀ i, i < d → Root l A (ev i)) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨fun _ => 0, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
  | succ d ih =>
    intro size
    obtain ⟨ev, distinct, roots⟩ := ih (by omega)
    have more : ∃ s, Root l A s ∧ ∀ i, i < d → ev i ≠ s := by
      apply Classical.byContradiction
      intro none
      apply bad
      refine ⟨d, by omega, ev, distinct, fun s => ⟨?_, ?_⟩⟩
      · intro hs
        apply Classical.byContradiction
        intro absent
        exact none ⟨s, hs, fun i hi eq => absent ⟨i, hi, eq⟩⟩
      · rintro ⟨i, hi, eq⟩
        rw [← eq]
        exact roots _ hi
    obtain ⟨s, hs, new⟩ := more
    let f (i : Nat) := if i = d then s else ev i
    refine ⟨f, ?_, ?_⟩
    · intro i hi j hj ne
      unfold f
      split <;> split
      · omega
      · exact (new _ (by omega)).symm
      · exact new _ (by omega)
      · exact distinct _ (by omega) _ (by omega) ne
    · intro i hi
      unfold f
      split
      · exact hs
      · exact roots _ (by omega)
variable [One K] [Neg K] [Scalar K]
theorem counts_exist (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) : ∃ d, d ≤ l.length ∧ Counts l A d := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨ev, dist, roots⟩ := growRoots l A l.length bad (l.length+1) (Nat.le_refl _)
  obtain ⟨_, _, a, _⟩ := roots 0 (by omega)
  obtain ⟨ni, image, inj⟩ := listIndices l nd a
  obtain ⟨i, hi, vis⟩ := projection_candidate l nd full positive l.length ni
    (fun b => (image b).mp (full b)) inj A ha (fun _ => False) 0 ni
    (fun _ h => False.elim (by omega)) (fun _ h => False.elim (by omega))
    (l.length+1) ev dist roots (by omega)
  obtain ⟨x, ex, nx⟩ := roots i hi
  obtain ⟨_, _, falseT, _⟩ := vis x ex nx
  exact falseT
theorem counts_rootNumber (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) : Counts l A (rootNumber l A) := by
  obtain ⟨d, _, hd⟩ := counts_exist l nd full positive A ha
  rw [rootNumber_eq l A d hd]
  exact hd
theorem rootNumber_le (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) : rootNumber l A ≤ l.length := by
  obtain ⟨d, bound, hd⟩ := counts_exist l nd full positive A ha
  rw [rootNumber_eq l A d hd]
  exact bound
theorem rootNumber_repeat (l : List I) (A : Mat I K) (s : K)
    (hc : Counts l A (rootNumber l A)) (root : Root l A s) :
    rootNumber (lift l) (D A s) = rootNumber l A :=
  rootNumber_eq _ _ _ (count_repeat l A s _ hc root)
theorem rootNumber_fresh (l : List I) (A : Mat I K) (s : K)
    (hc : Counts l A (rootNumber l A)) (new : ¬ Root l A s) :
    rootNumber (lift l) (D A s) = rootNumber l A + 1 :=
  rootNumber_eq _ _ _ (count_fresh l A s _ hc new)
theorem rootNumber_orbit [DecidableEq I]
    (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) :
    GraphSym (orbit l A Q c) ∧ rootNumber l (orbit l A Q c) ≤ rootNumber l A :=
  orbit_bound l nd full (rootNumber l) (counts_rootNumber l nd full positive) A ha cover Q hQ c
end Augment
end
section
namespace NG.Release
open Augment
variable {J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K] [DecidableEq J]
theorem attainedNat (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ b, P b ∧ ∀ a, P a → b ≤ a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : ∃ a, P a ∧ a < n
    · obtain ⟨a,pa,lt⟩ := low
      exact ih a lt pa
    · exact ⟨n,hn,fun a pa => Nat.le_of_not_lt fun lt => low ⟨a,pa,lt⟩⟩
omit [Neg K] [Scalar K] in
theorem min_exists (l : List J) (G : J → J → Prop) (d : Mat J K → Nat)
    (nonempty : ∃ X : Mat J K, Valid l G X) : ∃ b, Infimum l G d b := by
  obtain ⟨X,hx⟩ := nonempty
  obtain ⟨b,⟨B,hb,rfl⟩,le⟩ :=
    attainedNat (fun k => ∃ A, Valid l G A ∧ d A = k) (d X) ⟨X,hx,rfl⟩
  exact ⟨_,fun A ha => le (d A) ⟨A,ha,rfl⟩,fun _ lower => lower B hb⟩
noncomputable def minRoots (K : Type) [Zero K] [One K] [Add K] [Mul K]
    (l : List J) (G : J → J → Prop) : Nat := by
  classical
  exact if h : ∃ b, Infimum l G (rootNumber (K := K) l) b then Classical.choose h else 0
theorem min_correct (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (sym : ∀ i j, G i j → G j i)
    (spectral : ∀ X : Mat J K, GraphSym X → SpectralCover l X)
    (pos : Positive l K) (smooth : OrbitCharts l K) :
    Infimum l G (rootNumber (K := K) l) (minRoots K l G) := by
  let d := rootNumber (K := K) l
  have build := charts_of_orbit l nd full d (counts_rootNumber l nd full pos) spectral smooth
  have witness := existsValid l nd full G sym d build
  have h := min_exists l G d witness
  unfold minRoots
  rw [dif_pos h]
  exact Classical.choose_spec h
noncomputable def saving (K : Type) [Zero K] [One K] [Add K] [Mul K]
    {n : Nat} (G : Fin n → Fin n → Prop) : Nat :=
  n - minRoots K (List.finRange n) G
end NG.Release
end
section
namespace NG.Release
open Augment Augment.Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem positive_of_cover (l : List I)
    (spectral : ∀ X : Mat I K, GraphSym X → SpectralCover l X) :
    Positive l K := by
  intro x hx sq
  obtain ⟨a, ha⟩ := hx
  let X : Mat I K := fun i j => x i * x j
  have sx : GraphSym X := fun _ _ => mcm _ _
  obtain ⟨r, y, hy, nonorth⟩ := spectral X sx x ⟨a, ha⟩
  let b := total l (fun i => y i * x i)
  have hb : b ≠ 0 := nonorth
  have row : ∀ i, x i * b = r * y i := by
    intro i
    rw [← hy i]
    unfold b
    rw [← total_mul]
    apply total_eq
    intro j _
    change x i * (y j * x j) = (x i * x j) * y j
    rw [mcm (y j) (x j), mas]
  have identity : b * total l (fun i => x i * x i) = r * b := by
    change b * total l (fun i => x i * x i) = r * total l (fun i => y i * x i)
    rw [← total_mul, ← total_mul]
    apply total_eq
    intro i _
    rw [← mas b, mcm b (x i), row, mas]
  rw [sq, mrz] at identity
  have hr : r = 0 := mul_cancel r 0 b hb (identity.symm.trans (mlz _).symm)
  have h := row a
  rw [hr, mlz] at h
  exact ha (mul_cancel _ _ b hb (h.trans (mlz _).symm))
theorem positive_drop (l : List I) (pos : Positive (lift l) K) :
    Positive l K := by
  intro x hx sq
  obtain ⟨i, hi⟩ := hx
  let y : Option I → K
    | none => 0
    | some j => x j
  apply pos y ⟨some i, hi⟩
  rw [split_total]
  change 0 * (0 : K) + total l (fun j => x j * x j) = 0
  rw [mrz, alz, sq]
end NG.Release
end
section
namespace NG.Release
open Augment Augment.Scalar
variable {J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem perm_total (l t : List J) (p : l.Perm t) :
    total (K := K) l = total t := by
  funext f
  induction p with
  | nil => rfl
  | cons i _ ih => rw [total, total, ih]
  | swap i j l =>
    simp only [total]
    rw [← aas, acm (f j) (f i), aas]
  | trans _ _ ih jh => exact ih.trans jh
theorem perm_mm (l t : List J) (p : l.Perm t) :
    mm (K := K) l = mm t := by
  unfold mm
  rw [perm_total l t p]
theorem perm_mv (l t : List J) (p : l.Perm t) :
    mv (K := K) l = mv t := by
  unfold mv
  rw [perm_total l t p]
theorem perm_trm (l t : List J) (p : l.Perm t) :
    trm (K := K) l = trm t := by
  unfold trm
  rw [perm_total l t p, perm_mm l t p]
theorem perm_counts (l t : List J) (p : l.Perm t) (A : Mat J K) (d : Nat) :
    Counts l A d ↔ Counts t A d := by
  unfold Counts Root Eigen
  rw [perm_mv l t p]
theorem perm_rootNumber (l t : List J) (p : l.Perm t) :
    rootNumber (K := K) l = rootNumber t := by
  funext A
  by_cases h : ∃ d, Counts l A d
  · obtain ⟨d, hd⟩ := h
    exact (rootNumber_eq l A d hd).trans
      (rootNumber_eq t A d ((perm_counts l t p A d).mp hd)).symm
  · have h' : ¬ ∃ d, Counts t A d := by
      rintro ⟨d, hd⟩
      exact h ⟨d, (perm_counts l t p A d).mpr hd⟩
    unfold rootNumber
    rw [dif_neg h, dif_neg h']
variable [DecidableEq J]
theorem perm_mpow (l t : List J) (p : l.Perm t) :
    mpow (K := K) l = mpow t := by
  funext A k
  induction k with
  | zero => rfl
  | succ k ih => rw [mpow, mpow, perm_mm l t p, ih]
theorem perm_smp (l t : List J) (p : l.Perm t) (G : J → J → Prop) :
    RelativeSMP (K := K) l G = RelativeSMP t G := by
  unfold RelativeSMP Comm TraceTest
  rw [perm_mm l t p, perm_trm l t p, perm_mpow l t p, p.length_eq]
theorem perm_valid (l t : List J) (p : l.Perm t) (G : J → J → Prop) :
    Valid (K := K) l G = Valid t G := by
  unfold Valid
  rw [perm_smp l t p G]
theorem perm_inf (l t : List J) (p : l.Perm t) (G : J → J → Prop) (q : Nat) :
    Infimum l G (rootNumber (K := K) l) q ↔ Infimum t G (rootNumber (K := K) t) q := by
  unfold Infimum
  rw [perm_rootNumber l t p, perm_valid l t p G]
end NG.Release
end
section
namespace NG.Release
open Augment
variable {I J K L : Type}
def reindex (i : I → J) (X : J → J → L) : I → I → L :=
  fun a b => X (i a) (i b)
theorem reindex_inverse (i : I → J) (j : J → I) (ji : ∀ a, j (i a) = a)
    (X : I → I → L) : reindex i (reindex j X) = X := by
  funext a b
  simp only [reindex, ji]
theorem map_inverse (l : List I) (i : I → J) (j : J → I) (ji : ∀ a, j (i a) = a) :
    (l.map i).map j = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ji, ih]
variable [Zero K] [Add K] [Mul K]
theorem transport_mm (l : List I) (i : I → J) (A B : Mat J K) :
    mm l (reindex i A) (reindex i B) = reindex i (mm (l.map i) A B) := by
  funext a b
  exact (total_map l i (fun k => A (i a) k * B k (i b))).symm
theorem transport_trm (l : List I) (i : I → J) (A B : Mat J K) :
    trm l (reindex i A) (reindex i B) = trm (l.map i) A B := by
  unfold trm
  rw [transport_mm, total_map]
  rfl
theorem transport_mv (l : List I) (i : I → J) (A : Mat J K) (x : J → K) (a : I) :
    mv l (reindex i A) a (fun b => x (i b)) = mv (l.map i) A (i a) x :=
  (total_map l i (fun b => A (i a) b * x b)).symm
private theorem root_pull (l : List I) (i : I → J) (j : J → I)
    (ij : ∀ b, i (j b) = b) (A : Mat J K) (r : K)
    (h : Root (l.map i) A r) : Root l (reindex i A) r := by
  obtain ⟨x, hx, b, hb⟩ := h
  refine ⟨fun a => x (i a), ?_, j b, ?_⟩
  · intro a
    exact (transport_mv l i A x a).trans (hx (i a))
  · change x (i (j b)) ≠ 0
    rw [ij]
    exact hb
theorem transport_root (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b) (A : Mat J K) (r : K) :
    Root l (reindex i A) r ↔ Root (l.map i) A r := by
  refine ⟨?_, root_pull l i j ij A r⟩
  intro h
  have hp := root_pull (l.map i) j i ji (reindex i A) r
  rw [map_inverse l i j ji, reindex_inverse j i ij] at hp
  exact hp h
theorem transport_counts (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b) (A : Mat J K) (d : Nat) :
    Counts l (reindex i A) d ↔ Counts (l.map i) A d := by
  constructor
  · rintro ⟨ev, distinct, list⟩
    exact ⟨ev, distinct, fun r => (transport_root l i j ji ij A r).symm.trans (list r)⟩
  · rintro ⟨ev, distinct, list⟩
    exact ⟨ev, distinct, fun r => (transport_root l i j ji ij A r).trans (list r)⟩
theorem transport_rootNumber (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b) (A : Mat J K) :
    rootNumber l (reindex i A) = rootNumber (l.map i) A := by
  classical
  by_cases h : ∃ d, Counts (l.map i) A d
  · obtain ⟨d, hd⟩ := h
    rw [rootNumber_eq _ _ _ ((transport_counts l i j ji ij A d).mpr hd),
      rootNumber_eq _ _ _ hd]
  · have hn : ¬ ∃ d, Counts l (reindex i A) d := by
      rintro ⟨d, hd⟩
      exact h ⟨d, (transport_counts l i j ji ij A d).mp hd⟩
    unfold rootNumber
    rw [dif_neg hn, dif_neg h]
variable [One K] [DecidableEq I] [DecidableEq J]
theorem transport_mpow (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (A : Mat J K) (k : Nat) :
    mpow l (reindex i A) k = reindex i (mpow (l.map i) A k) := by
  induction k with
  | zero =>
    funext a b
    change (if a = b then (1 : K) else 0) = (if i a = i b then 1 else 0)
    by_cases e : a = b
    · subst b
      rw [if_pos rfl, if_pos rfl]
    · have ne : i a ≠ i b := fun he =>
        e ((ji a).symm.trans ((congrArg j he).trans (ji b)))
      rw [if_neg e, if_neg ne]
  | succ k ih =>
    rw [mpow, mpow, ih, transport_mm]
theorem transport_traceTest (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (A B : Mat J K) :
    TraceTest l (reindex i A) (reindex i B) ↔ TraceTest (l.map i) A B := by
  unfold TraceTest
  simp only [List.length_map, transport_mpow l i j ji, transport_trm]
private theorem smp_push (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K)
    (h : RelativeSMP l (reindex i G) (reindex i A)) :
    RelativeSMP (l.map i) G A := by
  intro B hs hp hc ht u v
  have hs' : GraphSym (reindex i B) := fun a b => hs (i a) (i b)
  have hp' : Pat (reindex i G) (reindex i B) :=
    ⟨fun a => hp.1 (i a), fun a b => hp.2 (i a) (i b)⟩
  have hc' : Comm l (reindex i A) (reindex i B) := by
    intro a b
    rw [transport_mm, transport_mm]
    exact hc (i a) (i b)
  have ht' := (transport_traceTest l i j ji A B).mpr ht
  have hz := h (reindex i B) hs' hp' hc' ht' (j u) (j v)
  change B (i (j u)) (i (j v)) = 0 at hz
  rw [ij, ij] at hz
  exact hz
theorem transport_smp (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K) :
    RelativeSMP l (reindex i G) (reindex i A) ↔ RelativeSMP (l.map i) G A := by
  refine ⟨smp_push l i j ji ij G A, ?_⟩
  have hp := smp_push (l.map i) j i ij ji (reindex i G) (reindex i A)
  rw [map_inverse l i j ji, reindex_inverse j i ij, reindex_inverse j i ij] at hp
  exact hp
omit [One K] [Add K] [Mul K] [DecidableEq I] [DecidableEq J] in
private theorem exact_pull (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (G : J → J → Prop) (A : Mat J K)
    (h : exactGraph G A) : exactGraph (reindex i G) (reindex i A) := by
  refine ⟨fun a b => h.1 (i a) (i b), ?_⟩
  intro a b ne
  exact h.2 (i a) (i b) (fun he => ne ((ji a).symm.trans ((congrArg j he).trans (ji b))))
omit [One K] [Add K] [Mul K] [DecidableEq I] [DecidableEq J] in
theorem transport_exactGraph (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K) :
    exactGraph (reindex i G) (reindex i A) ↔ exactGraph G A := by
  refine ⟨?_, exact_pull i j ji G A⟩
  have hp := exact_pull j i ij (reindex i G) (reindex i A)
  rw [reindex_inverse j i ij, reindex_inverse j i ij] at hp
  exact hp
theorem transport_valid (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K) :
    Valid l (reindex i G) (reindex i A) ↔ Valid (l.map i) G A := by
  unfold Valid
  rw [transport_exactGraph i j ji ij, transport_smp l i j ji ij]
theorem transport_lower (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (a : Nat) :
    (∀ X : Mat I K, Valid l (reindex i G) X → a ≤ rootNumber l X) ↔
    (∀ A : Mat J K, Valid (l.map i) G A → a ≤ rootNumber (l.map i) A) := by
  constructor
  · intro h A hA
    rw [← transport_rootNumber l i j ji ij A]
    exact h _ ((transport_valid l i j ji ij G A).mpr hA)
  · intro h X hX
    have hv := (transport_valid l i j ji ij G (reindex j X)).mp
    rw [reindex_inverse i j ji] at hv
    have he := h _ (hv hX)
    rw [← transport_rootNumber l i j ji ij, reindex_inverse i j ji] at he
    exact he
theorem transport_inf (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (q : Nat) :
    Infimum l (fun a b => G (i a) (i b)) (rootNumber (K := K) l) q ↔
      Infimum (l.map i) G (rootNumber (K := K) (l.map i)) q := by
  have lower := transport_lower (K := K) l i j ji ij G
  constructor
  · intro h
    exact ⟨(lower q).mp h.1, fun a ha => h.2 a ((lower a).mpr ha)⟩
  · intro h
    exact ⟨(lower q).mpr h.1, fun a ha => h.2 a ((lower a).mp ha)⟩
end NG.Release
end
section
namespace Augment
variable {m : Nat}
def skipV (v : Fin (m+1)) (i : Fin m) : Fin (m+1) :=
  ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
def unskipV (v x : Fin (m+1)) : Option (Fin m) :=
  if h : x = v then none else
    some ⟨if x.val < v.val then x.val else x.val-1, by split <;> omega⟩
def extendV (v : Fin (m+1)) : Option (Fin m) → Fin (m+1)
  | none => v
  | some i => skipV v i
theorem skipV_ne (v : Fin (m+1)) (i : Fin m) : skipV v i ≠ v := by
  intro he
  have eq := congrArg Fin.val he
  dsimp only [skipV] at eq
  split at eq <;> omega
theorem unskipV_self (v : Fin (m+1)) : unskipV v v = none := by
  rw [unskipV, dif_pos rfl]
theorem unskipV_skipV (v : Fin (m+1)) (i : Fin m) :
    unskipV v (skipV v i) = some i := by
  rw [unskipV, dif_neg (skipV_ne v i)]
  apply congrArg some
  apply Fin.ext
  dsimp only [skipV]
  by_cases h : i.val < v.val
  · simp only [if_pos h]
  · simp only [if_neg h, if_neg (show ¬ i.val+1 < v.val by omega), Nat.add_sub_cancel]
theorem extendV_unskipV (v x : Fin (m+1)) : extendV v (unskipV v x) = x := by
  by_cases h : x = v
  · subst x
    rw [unskipV_self]
    rfl
  rw [unskipV, dif_neg h]
  apply Fin.ext
  dsimp only [extendV, skipV]
  by_cases hlt : x.val < v.val
  · simp only [if_pos hlt]
  · simp only [if_neg hlt, if_neg (show ¬ x.val-1 < v.val by omega)]
    omega
theorem unskipV_extendV (v : Fin (m+1)) (a : Option (Fin m)) :
    unskipV v (extendV v a) = a := by
  cases a with
  | none => exact unskipV_self v
  | some i => exact unskipV_skipV v i
theorem extendV_inj (v : Fin (m+1)) (a b : Option (Fin m))
    (h : extendV v a = extendV v b) : a = b := by
  have e := congrArg (unskipV v) h
  rw [unskipV_extendV, unskipV_extendV] at e
  exact e
theorem unskipV_inj (v x y : Fin (m+1)) (h : unskipV v x = unskipV v y) :
    x = y := by
  have e := congrArg (extendV v) h
  rw [extendV_unskipV, extendV_unskipV] at e
  exact e
theorem skipV_inj (v : Fin (m+1)) (i j : Fin m) (h : skipV v i = skipV v j) :
    i = j :=
  Option.some.inj (extendV_inj v (some i) (some j) h)
theorem skipV_covers (v x : Fin (m+1)) (h : x ≠ v) :
    ∃ i, skipV v i = x := by
  have e := extendV_unskipV v x
  cases ha : unskipV v x with
  | none =>
    rw [ha] at e
    exact False.elim (h e.symm)
  | some i =>
    rw [ha] at e
    exact ⟨i, e⟩
theorem map_extendV_perm (v : Fin (m+1)) :
    ((lift (List.finRange m)).map (extendV v)).Perm (List.finRange (m+1)) := by
  have nd := map_nd _ (extendV v) (extendV_inj v)
    (lift_nd (List.finRange m) (List.nodup_finRange m))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange (m+1))).mpr
  intro x
  constructor
  · exact fun _ => List.mem_finRange x
  · intro _
    exact List.mem_map.mpr ⟨unskipV v x,
      lift_full _ (fun i => List.mem_finRange i) _, extendV_unskipV v x⟩
abbrev erasedGraph (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1)) :
    Fin m → Fin m → Prop := fun i j => G (skipV v i) (skipV v j)
abbrev newNeighbors (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1)) :
    Fin m → Prop := fun i => G v (skipV v i)
abbrev optionGraph (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1)) :
    Option (Fin m) → Option (Fin m) → Prop :=
  extended (erasedGraph G v) (newNeighbors G v)
theorem optionGraph_eq (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1))
    (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬ G i i) :
    optionGraph G v = (fun a b => G (extendV v a) (extendV v b)) := by
  funext a b
  apply propext
  cases a <;> cases b
  · exact ⟨False.elim, loopless v⟩
  · exact Iff.rfl
  · exact ⟨sym _ _, sym _ _⟩
  · exact Iff.rfl
theorem triangle_transport (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1))
    (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬ G i i) (s : Nat)
    (h : ∀ a : Nat, ∀ g : Fin a → Option (Fin m),
      (∀ i j, g i = g j → i = j) →
      (∀ i, optionGraph G v none (g i) ∧
        ∃ w, optionGraph G v none w ∧ optionGraph G v (g i) w) → a ≤ s) :
    ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ s := by
  intro a g hi hg
  have transport (x y : Fin (m+1)) (e : G x y) :
      optionGraph G v (unskipV v x) (unskipV v y) := by
    simpa only [optionGraph_eq G v sym loopless, extendV_unskipV] using e
  have start (y : Fin (m+1)) (e : G v y) :
      optionGraph G v none (unskipV v y) := by
    have t := transport v y e
    rw [unskipV_self] at t
    exact t
  apply h a (fun i => unskipV v (g i)) (fun i j he => hi i j (unskipV_inj v _ _ he))
  intro i
  obtain ⟨e, w, ew, eg⟩ := hg i
  exact ⟨start _ e, unskipV v w, start _ ew, transport _ _ eg⟩
def finEnumeration (m : Nat) (hm : 1 ≤ m) :
    NG.Release.Enumeration (List.finRange m) m where
  nd := List.nodup_finRange m
  full := fun i => List.mem_finRange i
  ni := fun i => if h : i < m then ⟨i,h⟩ else ⟨0,hm⟩
  onto := by
    intro a
    refine ⟨a.val, a.isLt, ?_⟩
    rw [dif_pos a.isLt]
  inj := by
    intro i hi j hj he
    rw [dif_pos hi, dif_pos hj] at he
    exact congrArg Fin.val he
theorem finEnumeration_ni (m : Nat) (hm : 1 ≤ m) (i : Nat) (hi : i < m) :
    (finEnumeration m hm).ni i = ⟨i, hi⟩ := by
  dsimp only [finEnumeration]
  rw [dif_pos hi]
end Augment
end
section
namespace NG.Release
open Augment
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
structure Background (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K] : Prop where
  spectral : ∀ {J : Type} [DecidableEq J] (l : List J), l.Nodup → (∀ i, i ∈ l) →
    ∀ X : Mat J K, GraphSym X → SpectralCover l X
  coordinates : ∀ {J : Type} [DecidableEq J] (l : List J), l.Nodup → (∀ i, i ∈ l) →
    Coordinates l K
theorem goodMin (bg : Background K) {J : Type} [DecidableEq J]
    (l : List J) (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (G : J → J → Prop) (sym : ∀ i j, G i j → G j i) :
    Infimum l G (rootNumber (K := K) l) (minRoots K l G) := by
  have spec := bg.spectral l nd all
  exact min_correct l nd all G sym spec (positive_of_cover l spec)
    (orbitCharts l nd all (bg.coordinates l nd all))
theorem H3 (bg : Background K) (m : Nat) (G : Fin (m+1) → Fin (m+1) → Prop)
    (v : Fin (m+1)) (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬G i i)
    (hm : 1 ≤ m) :
    saving K (erasedGraph G v) ≤ saving K G ∧
    (saving K (erasedGraph G v) = saving K G →
      ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ saving K G) := by
  let l := List.finRange m
  let u := finEnumeration m hm
  let F := erasedGraph G v
  let T := newNeighbors G v
  let b := minRoots K (List.finRange (m+1)) G
  have sg : ∀ i j, F i j → F j i := fun i j => sym (skipV v i) (skipV v j)
  have lg : ∀ i, ¬F i i := fun i => loopless (skipV v i)
  have small := goodMin bg l u.nd u.full F sg
  have big : Infimum (lift l) (optionGraph G v) (rootNumber (K := K) (lift l)) b := by
    rw [optionGraph_eq G v sym loopless]
    apply (transport_inf (K := K) (lift l) (extendV v) (unskipV v)
      (unskipV_extendV v) (extendV_unskipV v) G b).mpr
    apply (perm_inf (K := K) _ _ (map_extendV_perm v) G b).mpr
    exact goodMin bg _ (List.nodup_finRange (m+1)) (fun i => List.mem_finRange i) G sym
  have nd := lift_nd l u.nd
  have full := lift_full l u.full
  have spectral := bg.spectral (lift l) nd full
  have pos := positive_of_cover (lift l) spectral
  have old := positive_drop l pos
  have step := H3_of_orbit l m u old F sg lg T
    (rootNumber l) (counts_rootNumber l u.nd u.full old)
    (rootNumber (lift l)) (counts_rootNumber (lift l) nd full pos)
    (fun X c _ hx => rootNumber_eq _ X c hx)
    spectral (orbitCharts _ nd full (bg.coordinates _ nd full))
    (minRoots K l F) b small big
  exact ⟨step.1,fun eq => triangle_transport G v sym loopless _ (step.2 eq)⟩
end NG.Release
end
section
namespace LongPathDegree
abbrev Inj {α β : Type} (f : α → β) := ∀ i j, f i = f j → i = j
private theorem mapNodup {α β : Type} {f : α → β} (hf : Inj f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact hx (hf _ _ he ▸ hy)
private theorem cardLe {k n : Nat} (f : Fin k → Fin n) (hf : Inj f) : k ≤ n := by
  have h := (mapNodup hf (List.nodup_finRange k)).length_le_of_subset
    (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using h
private theorem count {k n : Nat} {f : Fin k → Nat} (hf : Inj f)
    (hb : ∀ i, f i < n) : k ≤ n :=
  cardLe (fun i => ⟨f i, hb i⟩) (fun i j h => hf i j (congrArg Fin.val h))
private theorem far {k : Nat} (hk : 1 ≤ k) {f : Fin k → Nat} (hf : Inj f) :
    ∃ i, k ≤ f i + 1 := by
  apply Classical.byContradiction
  intro hn
  have h := count (n := k-1) hf (by
    intro i
    have : ¬ k ≤ f i + 1 := fun he => hn ⟨i, he⟩
    omega)
  omega
private theorem greatest {P : Nat → Prop} (n : Nat) (h : ∃ i, i ≤ n ∧ P i) :
    ∃ i, P i ∧ ∀ j, j ≤ n → P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, _, hi⟩ := h
    exact ⟨i, hi, fun _ _ _ => by omega⟩
  | succ n ih =>
    by_cases hy : P (n+1)
    · exact ⟨n+1, hy, fun _ h _ => h⟩
    have step : ∀ i, i ≤ n+1 → P i → i ≤ n := by
      intro i hi hp
      have : i ≠ n+1 := fun he => hy (he ▸ hp)
      omega
    obtain ⟨j, hj, hp⟩ := h
    obtain ⟨i, hi, hm⟩ := ih ⟨j, step j hj hp, hp⟩
    exact ⟨i, hi, fun k hk hpk => hm k (step k hk hpk) hpk⟩
private theorem least {P : Nat → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    refine ⟨n, hn, ?_⟩
    intro j hj
    have : ¬ j < n := fun he => h ⟨j, he, hj⟩
    omega
variable {n l k s : Nat}
abbrev GraphRel (n : Nat) := Fin n → Fin n → Prop
abbrev Region (n : Nat) := Fin n → Prop
def GraphSym (R : GraphRel n) := ∀ i j, R i j → R j i
def NoLoops (R : GraphRel n) := ∀ i, ¬ R i i
def Inside (D : Region n) (p : Fin l → Fin n) := ∀ i, D (p i)
def Avoid {m : Nat} (p : Fin l → Fin n) (q : Fin m → Fin n) :=
  ∀ i j, p i ≠ q j
def VertexPath (R : GraphRel n) (p : Fin l → Fin n) :=
  Inj p ∧ ∀ i j, j.val = i.val+1 → R (p i) (p j)
def VertexCycle (R : GraphRel n) (p : Fin l → Fin n) :=
  3 ≤ l ∧ VertexPath R p ∧ ∀ i j, i.val+1 = l → j.val = 0 → R (p i) (p j)
def Longest (R : GraphRel n) (D : Region n) (p : Fin l → Fin n) :=
  1 ≤ l ∧ VertexPath R p ∧ Inside D p ∧
    ∀ m (q : Fin m → Fin n), VertexPath R q → Inside D q → m ≤ l
def AtLeast (k : Nat) (P : Region n) :=
  ∃ f : Fin k → Fin n, Inj f ∧ ∀ i, P (f i)
def MinDeg (R : GraphRel n) (D : Region n) (k : Nat) :=
  ∀ x, D x → AtLeast k (fun y => R x y ∧ D y)
variable {R : GraphRel n} {D : Region n} {p : Fin l → Fin n}
theorem longestPath (R : GraphRel n) (D : Region n) (hD : ∃ x, D x) :
    ∃ l, ∃ p : Fin l → Fin n, Longest R D p := by
  obtain ⟨x, hx⟩ := hD
  have hn := x.isLt
  let P := fun m => 1 ≤ m ∧ ∃ q : Fin m → Fin n, VertexPath R q ∧ Inside D q
  have one : P 1 := by
    refine ⟨by omega, fun _ => x, ⟨?_, ?_⟩, fun _ => hx⟩
    · intro i j _
      exact Fin.ext (by omega)
    · intro i j hij
      omega
  obtain ⟨l, ⟨hl, p, hp, hd⟩, hm⟩ := greatest (P:=P) n ⟨1, by omega, one⟩
  refine ⟨l, p, hl, hp, hd, ?_⟩
  intro m q hq ht
  by_cases hm0 : 1 ≤ m
  · exact hm m (cardLe q hq.1) ⟨hm0, q, hq, ht⟩
  omega
private theorem reverseLongest (hs : GraphSym R) (h : Longest R D p) :
    Longest R D (fun i : Fin l => p ⟨l-1-i.val, by omega⟩) := by
  obtain ⟨hl, ⟨hi, he⟩, hd, hm⟩ := h
  refine ⟨hl, ⟨?_, ?_⟩, fun _ => hd _, hm⟩
  · intro i j hij
    have := congrArg Fin.val (hi _ _ hij)
    simp only at this
    exact Fin.ext (by omega)
  · intro i j hij
    apply hs
    apply he
    simp only
    omega
theorem firstOn (h : Longest R D p) (i : Fin l) (hi : i.val = 0)
    (x : Fin n) (hx : D x) (hr : R x (p i)) : ∃ j, p j = x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨hl, ⟨hinj, he⟩, hd, hm⟩ := h
  let q : Fin (l+1) → Fin n := fun j =>
    if hj : j.val = 0 then x else p ⟨j.val-1, by omega⟩
  have hq : VertexPath R q := by
    constructor
    · intro a b hab
      dsimp only [q] at hab
      split at hab <;> split at hab
      · exact Fin.ext (by omega)
      · exact False.elim (bad ⟨_, hab.symm⟩)
      · exact False.elim (bad ⟨_, hab⟩)
      · have := congrArg Fin.val (hinj _ _ hab)
        simp only at this
        exact Fin.ext (by omega)
    · intro a b hab
      dsimp only [q]
      split <;> split
      · omega
      · have eq : (⟨b.val-1, by omega⟩ : Fin l) = i := Fin.ext (by simp only; omega)
        rw [eq]
        exact hr
      · omega
      · apply he
        simp only
        omega
  have hqd : Inside D q := by
    intro j
    dsimp only [q]
    split
    · exact hx
    · exact hd _
  have := hm _ q hq hqd
  omega
theorem closedOn (h : Longest R D p) (hc : VertexCycle R p) (i : Fin l)
    (x : Fin n) (hx : D x) (hr : R x (p i)) : ∃ j, p j = x := by
  let rot : Fin l → Fin l := fun j =>
    ⟨if i.val+j.val < l then i.val+j.val else i.val+j.val-l, by split <;> omega⟩
  let q := fun j => p (rot j)
  have hq : Longest R D q := by
    refine ⟨h.1, ⟨?_, ?_⟩, fun j => h.2.2.1 _, h.2.2.2⟩
    · intro a b hab
      have e := congrArg Fin.val (h.2.1.1 (rot a) (rot b) hab)
      dsimp only [rot] at e
      split at e <;> split at e <;> exact Fin.ext (by omega)
    · intro a b hab
      have u : (rot b).val = (rot a).val + 1 ∨
          ((rot a).val+1 = l ∧ (rot b).val = 0) := by
        dsimp only [rot]
        split <;> split <;> omega
      rcases u with h1 | ⟨h1, h2⟩
      · exact h.2.1.2 _ _ h1
      · exact hc.2.2 _ _ h1 h2
  let j : Fin l := ⟨0, h.1⟩
  have eq : rot j = i := by
    apply Fin.ext
    dsimp only [rot, j]
    split <;> omega
  have h0 : R x (q j) := by
    dsimp only [q]
    rw [eq]
    exact hr
  obtain ⟨a, ha⟩ := firstOn hq j rfl x hx h0
  exact ⟨rot a, ha⟩
theorem finiteSegment (hp : VertexPath R p) (a b : Fin l)
    (hab : a.val+2 ≤ b.val) (hr : R (p b) (p a)) :
    ∃ q : Fin (b.val+1-a.val) → Fin n, VertexCycle R q ∧
      ∀ i, ∃ j, q i = p j ∧ a.val ≤ j.val ∧ j.val ≤ b.val := by
  let ix : Fin (b.val+1-a.val) → Fin l := fun i => ⟨a.val+i.val, by omega⟩
  let q := fun i => p (ix i)
  refine ⟨q, ⟨by omega, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j hij
    have h := congrArg Fin.val (hp.1 (ix i) (ix j) hij)
    dsimp only [ix] at h
    exact Fin.ext (by omega)
  · intro i j hij
    apply hp.2 (ix i) (ix j)
    dsimp only [ix]
    omega
  · intro i j hi hj
    have e1 : ix i = b := Fin.ext (by dsimp only [ix]; omega)
    have e2 : ix j = a := Fin.ext (by dsimp only [ix]; omega)
    dsimp only [q]
    rw [e1, e2]
    exact hr
  · intro i
    exact ⟨ix i, rfl, by dsimp only [ix]; omega, by dsimp only [ix]; omega⟩
theorem crossing (hs : GraphSym R) (hp : VertexPath R p) (z e j u : Fin l)
    (hz : z.val = 0) (he : e.val+1 = l) (hju : j.val < u.val)
    (ht : R (p e) (p j)) (ha : R (p z) (p u))
    (hlen : 3 ≤ l+j.val+1-u.val) :
    ∃ q : Fin (l+j.val+1-u.val) → Fin n, VertexCycle R q ∧
      ∀ i, ∃ a, q i = p a := by
  let ix : Fin (l+j.val+1-u.val) → Fin l := fun i =>
    ⟨if i.val ≤ j.val then i.val else l+j.val-i.val, by split <;> omega⟩
  let q := fun i => p (ix i)
  refine ⟨q, ⟨hlen, ⟨?_, ?_⟩, ?_⟩, fun i => ⟨ix i, rfl⟩⟩
  · intro i t hit
    have h := congrArg Fin.val (hp.1 (ix i) (ix t) hit)
    dsimp only [ix] at h
    split at h <;> split at h <;> exact Fin.ext (by omega)
  · intro i t hit
    have cases : (ix t).val = (ix i).val + 1 ∨
        (ix i).val = (ix t).val + 1 ∨ (ix i).val = j.val ∧ (ix t).val = e.val := by
      dsimp only [ix]
      split <;> split <;> omega
    rcases cases with fwd | rev | ⟨eq1, eq2⟩
    · exact hp.2 _ _ fwd
    · exact hs _ _ (hp.2 _ _ rev)
    · dsimp only [q]
      rw [Fin.ext eq1, Fin.ext eq2]
      exact hs _ _ ht
  · intro i t hi ht0
    have e1 : ix i = u := Fin.ext (by dsimp only [ix]; split <;> omega)
    have e2 : ix t = z := Fin.ext (by dsimp only [ix]; split <;> omega)
    dsimp only [q]
    rw [e1, e2]
    exact hs _ _ ha
theorem firstNeighbors (hn : NoLoops R) (hs : GraphSym R) (h : Longest R D p)
    (hk : MinDeg R D k) (z : Fin l) (hz : z.val = 0) :
    ∃ f : Fin k → Fin l, Inj f ∧ ∀ i, 0 < (f i).val ∧ R (p z) (p (f i)) := by
  obtain ⟨g, hi, hg⟩ := hk (p z) (h.2.2.1 z)
  have hpos : ∀ i, ∃ j, p j = g i := fun i =>
    firstOn h z hz (g i) (hg i).2 (hs _ _ (hg i).1)
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hpos
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply hi
    rw [← hf i, ← hf j, hij]
  · intro i
    have ha : R (p z) (p (f i)) := by rw [hf i]; exact (hg i).1
    have ne : f i ≠ z := fun he => hn (p z) (he ▸ ha)
    exact ⟨by omega, ha⟩
theorem lastNeighbors (hn : NoLoops R) (hs : GraphSym R) (h : Longest R D p)
    (hk : MinDeg R D k) (e : Fin l) (he : e.val+1 = l) :
    ∃ f : Fin k → Fin l, Inj f ∧ ∀ i, (f i).val+1 < l ∧ R (p e) (p (f i)) := by
  let z : Fin l := ⟨0, by omega⟩
  obtain ⟨g, hi, hg⟩ := firstNeighbors hn hs (reverseLongest hs h) hk z rfl
  let f : Fin k → Fin l := fun i => ⟨l-1-(g i).val, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply hi
    have heq := congrArg Fin.val hij
    dsimp only [f] at heq
    exact Fin.ext (by omega)
  · intro i
    obtain ⟨h1, h2⟩ := hg i
    have eq : (⟨l-1-z.val, by omega⟩ : Fin l) = e :=
      Fin.ext (by dsimp only [z]; omega)
    rw [eq] at h2
    exact ⟨by dsimp only [f]; omega, h2⟩
private theorem countPair (S T : Fin k → Nat) (hS : Inj S) (hT : Inj T)
    (hne : ∀ i j, S i ≠ T j) (hs : ∀ i, S i < l) (ht : ∀ j, T j < l) :
    2*k ≤ l := by
  let f : Fin (2*k) → Nat := fun x =>
    if hx : x.val < k then S ⟨x.val, hx⟩ else T ⟨x.val-k, by omega⟩
  apply count (f:=f)
  · intro i j he
    dsimp only [f] at he
    split at he <;> split at he
    · have e := congrArg Fin.val (hS _ _ he)
      exact Fin.ext e
    · exact False.elim (hne _ _ he)
    · exact False.elim (hne _ _ he.symm)
    · have e := congrArg Fin.val (hT _ _ he)
      simp only at e
      exact Fin.ext (by omega)
  · intro i
    dsimp only [f]
    split
    · exact hs _
    · exact ht _
theorem endpointOrder (S T : Fin k → Nat) (hS : Inj S) (hT : Inj T)
    (hs : ∀ i, S i+1 < l) (ht : ∀ j, T j+1 < l) :
    (∃ i j, S i = T j) ∨
    (∃ i j, T j < S i ∧ 2*k + (S i - T j) ≤ l) ∨
    (∀ i j, S i < T j) := by
  by_cases meet : ∃ i j, S i = T j
  · exact Or.inl meet
  have ne : ∀ i j, S i ≠ T j := fun i j he => meet ⟨i,j,he⟩
  right
  by_cases inv : ∃ i j, T j < S i
  · left
    let P := fun d => ∃ i j, T j < S i ∧ S i - T j = d
    have hP : ∃ d, P d := by
      obtain ⟨i, j, hij⟩ := inv
      exact ⟨_, i, j, hij, rfl⟩
    obtain ⟨d, ⟨i, j, hij, hd⟩, hmin⟩ := least hP
    have sl (x) : S x ≤ T j ∨ S i ≤ S x := by
      by_cases h : T j < S x
      · have := hmin _ ⟨x, j, h, rfl⟩
        omega
      omega
    have tl (y) : T y ≤ T j ∨ S i ≤ T y := by
      by_cases h : T y < S i
      · have := hmin _ ⟨i, y, h, rfl⟩
        omega
      omega
    let f (x : Nat) := if x ≤ T j then x else x+1-d
    have fi {x y} (hx : x ≤ T j ∨ S i ≤ x) (hy : y ≤ T j ∨ S i ≤ y)
        (he : f x = f y) : x = y := by
      dsimp only [f] at he
      split at he <;> split at he <;> omega
    have fl {x} (hx : x+1 < l) : f x < l-d := by
      have := hs i
      dsimp only [f]
      split <;> omega
    have hcnt : 2*k ≤ l-d :=
      countPair (fun x => f (S x)) (fun y => f (T y))
        (fun a b h => hS a b (fi (sl a) (sl b) h))
        (fun a b h => hT a b (fi (tl a) (tl b) h))
        (fun a b h => ne a b (fi (sl a) (tl b) h))
        (fun a => fl (hs a)) (fun b => fl (ht b))
    have := hs i
    exact ⟨i, j, hij, by omega⟩
  · right
    intro i j
    have h : ¬ T j < S i := fun he => inv ⟨i, j, he⟩
    have := ne i j
    omega
private theorem secondFar (hk : 3 ≤ k) (S : Fin k → Nat) (hS : Inj S) (b : Nat)
    (hb : ∀ i, S i < b) : ∃ i, k ≤ S i + 2 ∧ S i + 1 < b := by
  apply Classical.byContradiction
  intro bad
  have bound (i) : S i + 2 < k ∨ S i + 1 = b := by
    have := hb i
    have u : ¬(k ≤ S i + 2 ∧ S i + 1 < b) := fun h => bad ⟨i, h⟩
    omega
  let f (i) := if S i + 1 = b then k-2 else S i
  have h : k ≤ k-1 := by
    apply count (f:=f)
    · intro i j he
      apply hS
      have := bound i
      have := bound j
      dsimp only [f] at he
      split at he <;> split at he <;> omega
    · intro i
      have := bound i
      dsimp only [f]
      split <;> omega
  omega
private theorem rightmost (hk : 1 ≤ k) (f : Fin k → Fin l) (hf : Inj f)
    (ha : ∀ i, 0 < (f i).val) : ∃ i, k ≤ (f i).val := by
  have hi : Inj (fun i => (f i).val-1) := by
    intro i j he
    dsimp only at he
    apply hf
    have := ha i
    have := ha j
    exact Fin.ext (by omega)
  obtain ⟨i, h⟩ := far hk hi
  have := ha i
  exact ⟨i, by omega⟩
private theorem leftmost (hk : 1 ≤ k) (f : Fin k → Fin l) (hf : Inj f)
    (ha : ∀ i, (f i).val+1 < l) : ∃ i, (f i).val+k+1 ≤ l := by
  have hi : Inj (fun i => l-2-(f i).val) := by
    intro i j he
    dsimp only at he
    apply hf
    have := ha i
    have := ha j
    exact Fin.ext (by omega)
  obtain ⟨i, h⟩ := far hk hi
  have := ha i
  exact ⟨i, by omega⟩
theorem localCycle (hn : NoLoops R) (hs : GraphSym R) (hD : ∃ x, D x)
    (hk : 2 ≤ k) (hdeg : MinDeg R D k) :
    ∃ m, ∃ q : Fin m → Fin n, VertexCycle R q ∧ Inside D q ∧ k+1 ≤ m := by
  obtain ⟨l,p,hp⟩ := longestPath R D hD
  have hl := hp.1
  let z : Fin l := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  obtain ⟨f, hf, ha⟩ := firstNeighbors hn hs hp hdeg z hz
  obtain ⟨i, hi⟩ := rightmost (by omega) f hf (fun i => (ha i).1)
  obtain ⟨q, hq, inc⟩ := finiteSegment hp.2.1 z (f i) (by omega) (hs _ _ (ha i).2)
  refine ⟨_, q, hq, ?_, by omega⟩
  intro a
  obtain ⟨b, he, _⟩ := inc a
  rw [he]
  exact hp.2.2.1 b
inductive Outcome (R : GraphRel n) (k : Nat) : Prop where
  | one {l : Nat} {p : Fin l → Fin n}
      (cycle : VertexCycle R p) (size : k ≤ l/2) : Outcome R k
  | two {l m : Nat} {p : Fin l → Fin n} {q : Fin m → Fin n}
      (c : VertexCycle R p) (d : VertexCycle R q) (disjoint : Avoid p q)
      (size : k ≤ l/2 + m/2) : Outcome R k
  | triangle {m : Nat} {q : Fin m → Fin n} {x y z : Fin n}
      (small : k = 2) (different : y ≠ z) (xy : R x y) (xz : R x z)
      (yz : R y z) (c : VertexCycle R q) (outside : ∀ i, q i ≠ x) : Outcome R k
private theorem outside {q : Fin l → Fin n} (hl : l < n) :
    ∃ x, ∀ j, q j ≠ x := by
  apply Classical.byContradiction
  intro bad
  have surj : ∀ x, ∃ j, q j = x := by
    intro x
    apply Classical.byContradiction
    intro hn
    exact bad ⟨x, fun j he => hn ⟨j, he⟩⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice surj
  have hfi : Inj f := by
    intro i j he
    rw [← hf i, ← hf j, he]
  have := cardLe f hfi
  omega
theorem closedAlternative (hn : NoLoops R) (hs : GraphSym R) (hsize : 2*k ≤ n)
    (hk : 2 ≤ k) (hdeg : MinDeg R (fun _ => True) k)
    (hc : VertexCycle R p) (hmax : Longest R (fun _ => True) p) (hbig : k+1 ≤ l) :
    Outcome R k := by
  by_cases h : 2*k ≤ l
  · exact .one hc (by omega)
  let D : Region n := fun x => ∀ j, p j ≠ x
  have hD : ∃ x, D x := outside (q:=p) (by omega)
  have hd : MinDeg R D k := by
    intro x hx
    obtain ⟨f, hi, hf⟩ := hdeg x True.intro
    refine ⟨f, hi, ?_⟩
    intro i
    refine ⟨(hf i).1, ?_⟩
    intro j he
    have hr : R x (p j) := by rw [he]; exact (hf i).1
    obtain ⟨a, ha⟩ := closedOn hmax hc j x True.intro hr
    exact hx a ha
  obtain ⟨m, q, hq, hinside, hlen⟩ := localCycle hn hs hD hk hd
  exact .two hc hq (fun i j => hinside j i) (by omega)
private theorem separatedAlternative (hs : GraphSym R) (hk : 2 ≤ k) (hp : VertexPath R p)
    (z e : Fin l) (hz : z.val = 0) (he : e.val+1 = l)
    (f g : Fin k → Fin l) (hf : Inj f) (hg : Inj g)
    (ha : ∀ i, 0 < (f i).val ∧ R (p z) (p (f i)))
    (hb : ∀ j, (g j).val+1 < l ∧ R (p e) (p (g j)))
    (ordered : ∀ i j, (f i).val-1 < (g j).val) :
    Outcome R k := by
  obtain ⟨j, hj⟩ := leftmost (by omega) g hg (fun j => (hb j).1)
  obtain ⟨q, hq, iq⟩ := finiteSegment hp (g j) e (by omega) (hb j).2
  by_cases k3 : 3 ≤ k
  · let S := fun i => (f i).val-1
    have hS : Inj S := by
      intro a b hab
      apply hf
      have := (ha a).1
      have := (ha b).1
      dsimp only [S] at hab
      exact Fin.ext (by omega)
    obtain ⟨i, hi, hsep⟩ := secondFar k3 S hS (g j).val (fun i => ordered i j)
    dsimp only [S] at hi hsep
    obtain ⟨c, hc, ic⟩ := finiteSegment hp z (f i) (by omega) (hs _ _ (ha i).2)
    refine Outcome.two hc hq ?_ (by omega)
    intro a b heq
    obtain ⟨x, hx, _, hx'⟩ := ic a
    obtain ⟨y, hy, hy', _⟩ := iq b
    rw [hx, hy] at heq
    have := hp.1 _ _ heq
    omega
  · obtain ⟨i, hi⟩ := rightmost (by omega) f hf (fun i => (ha i).1)
    obtain ⟨c, hc, _⟩ := finiteSegment hp z (f i) (by omega) (hs _ _ (ha i).2)
    by_cases long : 3 ≤ (f i).val
    · exact .one hc (by omega)
    let u : Fin l := ⟨1, by omega⟩
    have hu : u.val = 1 := rfl
    refine Outcome.triangle (by omega) (fun e => ?_) (hp.2 z u (by omega))
      (ha i).2 (hp.2 u (f i) (by omega)) hq ?_
    · have := hp.1 _ _ e
      omega
    · intro a heq
      obtain ⟨x, hx, hlo, _⟩ := iq a
      rw [hx] at heq
      have := hp.1 _ _ heq
      have := ordered i j
      omega
theorem minDegreeOutcome (hn : NoLoops R) (hs : GraphSym R) (hsize : 2*k ≤ n)
    (hk : 2 ≤ k) (hdeg : MinDeg R (fun _ => True) k) :
    Outcome R k := by
  obtain ⟨l,p,hp⟩ := longestPath R (fun _ => True) ⟨⟨0,by omega⟩,True.intro⟩
  have hl := hp.1
  let z : Fin l := ⟨0, by omega⟩
  let e : Fin l := ⟨l-1, by omega⟩
  have hz : z.val = 0 := rfl
  have he : e.val+1 = l := by dsimp only [e]; omega
  obtain ⟨f,hf,ha⟩ := firstNeighbors hn hs hp hdeg z hz
  obtain ⟨g,hg,hb⟩ := lastNeighbors hn hs hp hdeg e he
  let S (i) := (f i).val-1
  let T (j) := (g j).val
  have hS : Inj S := by
    intro i j h
    apply hf
    have := (ha i).1
    have := (ha j).1
    dsimp only [S] at h
    exact Fin.ext (by omega)
  have hT : Inj T := fun i j h => hg i j (Fin.ext h)
  have hsl (i) : S i + 1 < l := by
    have := (ha i).1
    dsimp only [S]
    omega
  rcases endpointOrder S T hS hT hsl (fun j => (hb j).1) with
    ⟨i, j, meet⟩ | ⟨i, j, inv, gap⟩ | ordered
  · obtain ⟨a, hlarge⟩ := rightmost (by omega) f hf (fun i => (ha i).1)
    have := (ha i).1
    dsimp only [S,T] at meet
    have len : l+(g j).val+1-(f i).val = l := by omega
    have cyc := crossing hs hp.2.1 z e (g j) (f i) hz he (by omega)
      (hb j).2 (ha i).2 (by omega)
    rw [len] at cyc
    obtain ⟨q, hq, _⟩ := cyc
    have hqm : Longest R (fun _ => True) q :=
      ⟨hl, hq.2.1, fun _ => True.intro, hp.2.2.2⟩
    exact closedAlternative hn hs hsize hk hdeg hq hqm (by omega)
  · dsimp only [S,T] at inv gap
    obtain ⟨q,hq,_⟩ := crossing hs hp.2.1 z e (g j) (f i) hz he (by omega)
      (hb j).2 (ha i).2 (by omega)
    exact .one hq (by omega)
  · exact separatedAlternative hs hk hp.2.1 z e hz he f g hf hg ha hb ordered
theorem longOrTwo (hn : NoLoops R) (hs : GraphSym R) (hsize : 2*k ≤ n)
    (hk : 3 ≤ k) (hdeg : MinDeg R (fun _ => True) k) :
    (∃ l, ∃ p : Fin l → Fin n, VertexCycle R p ∧ 2*k ≤ l) ∨
    (∃ l m, ∃ p : Fin l → Fin n, ∃ q : Fin m → Fin n,
      VertexCycle R p ∧ VertexCycle R q ∧ Avoid p q ∧ k ≤ l/2 + m/2) := by
  cases minDegreeOutcome hn hs hsize (by omega) hdeg with
  | one c h => exact Or.inl ⟨_, _, c, by omega⟩
  | two c d dis h => exact Or.inr ⟨_, _, _, _, c, d, dis, h⟩
  | triangle h => omega
private theorem succOnly {P : Region (n+1)} (h : AtLeast k (fun i : Fin n => P i.succ)) :
    AtLeast k P := by
  obtain ⟨f, hi, hf⟩ := h
  refine ⟨fun i => (f i).succ, ?_, hf⟩
  intro i j he
  apply hi
  exact Fin.succ_inj.mp he
private theorem succWithZero {P : Region (n+1)} (h0 : P 0)
    (h : AtLeast k (fun i : Fin n => P i.succ)) : AtLeast (k+1) P := by
  obtain ⟨f, hi, hf⟩ := h
  let g : Fin (k+1) → Fin (n+1) := fun i =>
    if h : i.val = 0 then 0 else (f ⟨i.val-1,by omega⟩).succ
  refine ⟨g, ?_, ?_⟩
  · intro i j he
    dsimp only [g] at he
    split at he <;> split at he
    · exact Fin.ext (by omega)
    · have hz := congrArg Fin.val he.symm
      exact False.elim (Nat.succ_ne_zero _ hz)
    · have hz := congrArg Fin.val he
      exact False.elim (Nat.succ_ne_zero _ hz)
    · have hh := Fin.succ_inj.mp he
      have heq := congrArg Fin.val (hi _ _ hh)
      simp only at heq
      exact Fin.ext (by omega)
  · intro i
    dsimp only [g]
    split
    · exact h0
    · exact hf _
private theorem partitionIndex (P : Region n) :
    ∃ a b, a+b=n ∧ AtLeast a P ∧ AtLeast b (fun i => ¬ P i) := by
  induction n with
  | zero =>
    exact ⟨0,0,rfl,⟨id, fun _ _ h => h, fun i => Fin.elim0 i⟩,
      ⟨id, fun _ _ h => h, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨a,b,h,hr,hb⟩ := ih (fun i => P i.succ)
    by_cases h0 : P 0
    · exact ⟨a+1,b,by omega,succWithZero h0 hr,succOnly hb⟩
    · exact ⟨a,b+1,by omega,succOnly hr,succWithZero (P:=fun i => ¬P i) h0 hb⟩
theorem complementEnumeration {B : GraphRel n}
    (swap : ∀ i j, i ≠ j → ¬ R i j → B i j) (v : Fin n)
    (low : ¬ AtLeast (s+1) (R v)) : AtLeast (n-1-s) (B v) := by
  let f : Fin (n-1) → Fin n := fun i =>
    ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
  have hi : Inj f := by
    intro i j he
    have hv := congrArg Fin.val he
    dsimp only [f] at hv
    split at hv <;> split at hv <;> exact Fin.ext (by omega)
  have hv (i) : v ≠ f i := by
    intro he
    have := congrArg Fin.val he
    dsimp only [f] at this
    split at this <;> omega
  obtain ⟨a,b,hab,⟨g,hg,hgr⟩,⟨q,hq,hqb⟩⟩ :=
    partitionIndex (fun i => R v (f i))
  have ha : a ≤ s := by
    apply Classical.byContradiction
    intro h
    apply low
    refine ⟨fun i => f (g ⟨i.val,by omega⟩), ?_, fun i => hgr _⟩
    intro i j he
    have heq := congrArg Fin.val (hg _ _ (hi _ _ he))
    exact Fin.ext heq
  refine ⟨fun i => f (q ⟨i.val,by omega⟩), ?_, ?_⟩
  · intro i j he
    have heq := congrArg Fin.val (hq _ _ (hi _ _ he))
    exact Fin.ext heq
  · intro i
    exact swap _ _ (hv _) (hqb _)
def CycleScores (R : GraphRel n) (s : Nat) : Prop :=
  (∀ (l : Nat) (p : Fin l → Fin n), VertexCycle R p → l/2 ≤ s) ∧
  (∀ (l m : Nat) (p : Fin l → Fin n) (q : Fin m → Fin n),
    VertexCycle R p → VertexCycle R q → Avoid p q → l/2 + m/2 ≤ s)
def TriangleBoundary (R : GraphRel n) (s : Nat) : Prop :=
  s = 1 → ∀ x y z, y ≠ z → R x y → R x z → R y z →
    ∀ (m : Nat) (q : Fin m → Fin n), VertexCycle R q → (∀ i, q i ≠ x) → False
theorem degreeLaw {B : GraphRel n} (hn : NoLoops R) (hs : GraphSym R)
    (swap : ∀ i j, i ≠ j → ¬ R i j → B i j)
    (hscore : CycleScores R s) (ht : TriangleBoundary R s)
    (hs1 : 1 ≤ s) (hn2 : 2*s+2 ≤ n) :
    ∃ (v : Fin n) (f : Fin (n-1-s) → Fin n),
      (∀ i j, f i = f j → i = j) ∧ ∀ i, B v (f i) := by
  apply Classical.byContradiction
  intro bad
  have mindeg : MinDeg R (fun _ => True) (s+1) := by
    intro v _
    have hv : AtLeast (s+1) (R v) := by
      apply Classical.byContradiction
      intro low
      exact bad ⟨v, complementEnumeration swap v low⟩
    obtain ⟨f, hi, hf⟩ := hv
    exact ⟨f, hi, fun i => ⟨hf i,True.intro⟩⟩
  cases minDegreeOutcome hn hs (by omega) (by omega) mindeg with
  | one c size =>
    have := hscore.1 _ _ c
    omega
  | two c d dis size =>
    have := hscore.2 _ _ _ _ c d dis
    omega
  | triangle small diff xy xz yz c away =>
    exact ht (by omega) _ _ _ diff xy xz yz _ _ c away
def LiftScores (R : GraphRel n) (s : Nat) (d : Fin n → Nat) : Prop :=
  ∀ x, d x ≤ s ∧ (d x = s →
    ∀ (a : Nat) (g : Fin a → Fin n), (∀ i j, g i = g j → i = j) →
      (∀ i, R x (g i) ∧ ∃ w, R x w ∧ R (g i) w) → a ≤ s)
def DeletedCycles (R : GraphRel n) (d : Fin n → Nat) : Prop :=
  ∀ x (m : Nat) (q : Fin m → Fin n), VertexCycle R q → (∀ i, q i ≠ x) → m/2 ≤ d x
theorem relabelCycle {m : Nat} (e : Fin m → Fin n)
    (hc : VertexCycle R p) (cov : ∀ i, ∃ j, e j = p i) :
    ∃ q : Fin l → Fin m, VertexCycle (fun i j => R (e i) (e j)) q ∧
      ∀ i, e (q i) = p i := by
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice cov
  refine ⟨q, ⟨hc.1, ⟨?_, ?_⟩, ?_⟩, hq⟩
  · intro i j hij
    apply hc.2.1.1
    rw [← hq i, ← hq j, hij]
  · intro i j hij
    change R (e (q i)) (e (q j))
    rw [hq i, hq j]
    exact hc.2.1.2 _ _ hij
  · intro i j hi hj
    change R (e (q i)) (e (q j))
    rw [hq i, hq j]
    exact hc.2.2 _ _ hi hj
theorem deletionTransport {m : Nat} (d : Fin n → Nat)
    (e : Fin n → Fin m → Fin n) (he : ∀ x y, y ≠ x → ∃ j, e x j = y)
    (hc : ∀ x (l : Nat) (q : Fin l → Fin m),
      VertexCycle (fun i j => R (e x i) (e x j)) q → l/2 ≤ d x) :
    DeletedCycles R d := by
  intro x l p hp ha
  obtain ⟨q, hq, _⟩ := relabelCycle (e x) hp (fun i => he x _ (ha i))
  exact hc x l q hq
theorem boundaryFromLift (hs : GraphSym R) (d : Fin n → Nat)
    (hl : LiftScores R s d) (hd : DeletedCycles R d) :
    TriangleBoundary R s := by
  intro small x y z different xy xz yz m q cycle away
  have h1 := hd x m q cycle away
  have h2 := cycle.1
  have h3 := (hl x).1
  have heq : d x = s := by omega
  let g : Fin 2 → Fin n := fun i => if i.val = 0 then y else z
  have hi : Inj g := by
    intro i j he
    dsimp only [g] at he
    split at he <;> split at he
    · exact Fin.ext (by omega)
    · exact False.elim (different he)
    · exact False.elim (different he.symm)
    · exact Fin.ext (by omega)
  have hh : ∀ i, R x (g i) ∧ ∃ w, R x w ∧ R (g i) w := by
    intro i
    dsimp only [g]
    split
    · exact ⟨xy, z, xz, yz⟩
    · exact ⟨xz, y, xy, hs _ _ yz⟩
  have := (hl x).2 heq 2 g hi hh
  omega
theorem h4FromCyclesAndLift {B : GraphRel n} (hn : NoLoops R) (hs : GraphSym R)
    (swap : ∀ i j, i ≠ j → ¬ R i j → B i j)
    (hscore : CycleScores R s) (d : Fin n → Nat)
    (hl : LiftScores R s d) (hd : DeletedCycles R d)
    (_order : 7 ≤ n) (hs1 : 1 ≤ s) (hn2 : 2*s+3 ≤ n) :
    ∃ (v : Fin n) (f : Fin (n-1-s) → Fin n),
      (∀ i j, f i = f j → i = j) ∧ ∀ i, B v (f i) :=
  degreeLaw hn hs swap hscore (boundaryFromLift hs d hl hd) hs1 (by omega)
end LongPathDegree
end
section
namespace LinearForest
abbrev GraphRel (n : Nat) := Fin n → Fin n → Prop
def Claw {n : Nat} (R : GraphRel n) : Prop :=
  ∃ v a b c, R v a ∧ R v b ∧ R v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
def VertexCycle {n : Nat} (R : GraphRel n) : Prop :=
  ∃ k : Nat, 3 ≤ k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧
    ∀ i j, (i.val + 1 = j.val ∨ (i.val + 1 = k ∧ j.val = 0)) → R (f i) (f j)
def Leaf {n : Nat} (R : GraphRel n) (S : Fin n → Prop) (v : Fin n) : Prop :=
  ∀ x y, S x → S y → R v x → R v y → x = y
def Ordered {m n : Nat} (R : GraphRel n) (f : Fin m → Fin n) : Prop :=
  ∀ i j, i.val < j.val → R (f i) (f j) → j.val = i.val + 1
private def prepend {α : Type} {m : Nat} (v : α) (f : Fin m → α) :
    Fin (m+1) → α := Fin.cases (motive := fun _ => α) v f
@[simp] private theorem prependZero {α : Type} {m : Nat} (v : α) (f : Fin m → α) :
    prepend v f 0 = v := by simp [prepend]
@[simp] private theorem prependSucc {α : Type} {m : Nat} (v : α) (f : Fin m → α)
    (i : Fin m) : prepend v f i.succ = f i := by simp [prepend]
private theorem prependInj {α : Type} {m : Nat} {v : α} {f : Fin m → α}
    (hf : Function.Injective f) (hv : ∀ i, v ≠ f i) :
    Function.Injective (prepend v f) := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (hv j (by simpa using h))
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (hv i (by simpa using h.symm))
    | succ j => exact congrArg Fin.succ (hf (by simpa using h))
private theorem zeroNat {n : Nat} : (0 : Fin (n+1)).val = 0 := rfl
private theorem succNat {n : Nat} (i : Fin n) : i.succ.val = i.val + 1 := rfl
private theorem tooMany (n : Nat) (f : Fin (n+1) → Fin n)
    (hf : Function.Injective f) : False := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    let g : Fin (n+1) → Fin n := fun i =>
      ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
        by
          have h : f i.succ ≠ f 0 := fun e => i.succ_ne_zero (hf e)
          split <;> omega⟩
    apply ih g
    intro i j h
    have hi : f i.succ ≠ f 0 := fun e => i.succ_ne_zero (hf e)
    have hj : f j.succ ≠ f 0 := fun e => j.succ_ne_zero (hf e)
    have hg := congrArg Fin.val h
    simp only [g] at hg
    have eq : f i.succ = f j.succ := by
      split at hg <;> split at hg <;> omega
    have hij := congrArg Fin.val (hf eq)
    simp only [succNat] at hij
    omega
private theorem full {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f) :
    ∀ v, ∃ i, f i = v := by
  intro v
  apply Classical.byContradiction
  intro hv
  exact tooMany n (prepend v f) (prependInj hf (fun i h => hv ⟨i, h.symm⟩))
private theorem skipVertex {m : Nat} (v : Fin (m+1)) :
    ∃ f : Fin m → Fin (m+1), Function.Injective f ∧ ∀ i, f i ≠ v := by
  let f : Fin m → Fin (m+1) := fun i =>
    ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have hi := congrArg Fin.val h
    simp only [f] at hi
    split at hi <;> split at hi <;> omega
  · intro i h
    have hi := congrArg Fin.val h
    simp only [f] at hi
    split at hi <;> omega
theorem leafIn {n : Nat} {R : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (acyclic : ¬ VertexCycle R) (S : Fin n → Prop) (nonempty : ∃ a, S a) :
    ∃ a, S a ∧ Leaf R S a := by
  apply Classical.byContradiction
  intro fail
  have grow : ∀ k : Nat, ∃ f : Fin (k+1) → Fin n, Function.Injective f ∧
      (∀ i, S (f i)) ∧ (∀ i j, i.val + 1 = j.val → R (f i) (f j)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, ha⟩ := nonempty
      exact ⟨fun _ => a, (fun _ _ _ => by omega), fun _ => ha,
        fun _ _ h => by omega⟩
    | succ k ih =>
      obtain ⟨f, inj, inside, path⟩ := ih
      have extend : ∃ y, S y ∧ R (f 0) y ∧ ∀ i, i.val = 1 → y ≠ f i := by
        apply Classical.byContradiction
        intro stop
        refine fail ⟨f 0, inside 0, ?_⟩
        intro a b ha hb ea eb
        have only : ∀ z, S z → R (f 0) z → ∃ i, i.val = 1 ∧ z = f i := by
          intro z hz ez
          apply Classical.byContradiction
          intro bad
          exact stop ⟨z, hz, ez, fun i hi he => bad ⟨i, hi, he⟩⟩
        obtain ⟨i, hi, ei⟩ := only a ha ea
        obtain ⟨j, hj, ej⟩ := only b hb eb
        exact ei.trans ((congrArg f (show i = j by omega)).trans ej.symm)
      obtain ⟨y, hy, ey, next⟩ := extend
      have fresh : ∀ i, y ≠ f i := by
        intro i he
        have hzero : i ≠ 0 := by
          intro hi
          exact loop (f 0) (by rw [he.trans (congrArg f hi)] at ey; exact ey)
        have nonzero : i.val ≠ 0 := fun h => hzero (Fin.ext h)
        have hone : i.val ≠ 1 := fun h => next i h he
        let g : Fin (i.val+1) → Fin (k+1) := fun j => ⟨j.val, by omega⟩
        apply acyclic
        refine ⟨i.val+1, by omega, fun j => f (g j), ?_, ?_⟩
        · intro a b eq
          have hg := congrArg Fin.val (inj eq)
          exact Fin.ext hg
        · intro a b h
          rcases h with h | ⟨ha, hb⟩
          · exact path (g a) (g b) h
          · have ga : g a = i := by apply Fin.ext; simp only [g]; omega
            have gb : g b = 0 := by apply Fin.ext; exact hb
            change R (f (g a)) (f (g b))
            rw [ga, gb, ← he]
            exact symm _ _ ey
      refine ⟨prepend y f, prependInj inj fresh, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => simpa using hy
        | succ i => simpa using inside i
      · intro i j h
        induction j using Fin.cases with
        | zero => simp only [zeroNat] at h; omega
        | succ j =>
          induction i using Fin.cases with
          | zero =>
            simp only [zeroNat, succNat] at h
            have hz : j = 0 := Fin.ext (by rw [zeroNat]; omega)
            simp only [prependZero, prependSucc, hz]
            exact symm _ _ ey
          | succ i =>
            simp only [succNat] at h
            simpa only [prependSucc] using path i j (by omega)
  obtain ⟨f, hf, _⟩ := grow n
  exact tooMany n f hf
private theorem dropOne {m n : Nat} {S : Fin n → Prop}
    (v : Fin n) (f : Fin (m+1) → Fin n) (hf : Function.Injective f)
    (hs : ∀ i, S (f i)) :
    ∃ g : Fin m → Fin n, Function.Injective g ∧ ∀ i, S (g i) ∧ g i ≠ v := by
  by_cases hv : ∃ i, f i = v
  · obtain ⟨j, hj⟩ := hv
    obtain ⟨p, hp, avoid⟩ := skipVertex j
    exact ⟨fun i => f (p i), fun _ _ h => hp (hf h),
      fun i => ⟨hs _, fun h => avoid i (hf (h.trans hj.symm))⟩⟩
  · refine ⟨fun i => f i.succ, ?_, fun i => ⟨hs _, fun h => hv ⟨i.succ, h⟩⟩⟩
    intro i j h
    have e : i.succ = j.succ := hf h
    have e' := congrArg Fin.val e
    simp only [succNat] at e'
    omega
private theorem arrangeFrom {n : Nat} {R : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∀ (m : Nat) (S : Fin n → Prop) (v : Fin n),
      S v → Leaf R S v →
      (∃ f : Fin (m+1) → Fin n, Function.Injective f ∧ ∀ i, S (f i)) →
      ∃ f : Fin (m+1) → Fin n, Function.Injective f ∧
        (∀ i, S (f i)) ∧ f 0 = v ∧ Ordered R f := by
  intro m
  induction m with
  | zero =>
    intro S v hv _ _
    exact ⟨fun _ => v, (fun _ _ _ => by omega), fun _ => hv,
      rfl, fun _ _ h _ => by omega⟩
  | succ m ih =>
    intro S v hv leaf supply
    obtain ⟨g, hg, sg⟩ := supply
    obtain ⟨p, hp, sp⟩ := dropOne (S := S) v g hg sg
    let T : Fin n → Prop := fun a => S a ∧ a ≠ v
    have tail : ∃ w, T w ∧ Leaf R T w ∧ ∀ y, T y → R v y → y = w := by
      by_cases adj : ∃ w, T w ∧ R v w
      · obtain ⟨w, hw, ew⟩ := adj
        refine ⟨w, hw, ?_, fun y hy ey => leaf _ _ hy.1 hw.1 ey ew⟩
        intro a b ha hb ea eb
        apply Classical.byContradiction
        intro ne
        exact small ⟨w, v, a, b, symm _ _ ew, ea, eb, ha.2.symm, hb.2.symm, ne⟩
      · obtain ⟨w, hw, lw⟩ := leafIn symm loop acyclic T ⟨p 0, sp 0⟩
        exact ⟨w, hw, lw, fun y hy ey => False.elim (adj ⟨y, hy, ey⟩)⟩
    obtain ⟨w, hw, lw, only⟩ := tail
    obtain ⟨f, hf, tf, first, ordered⟩ := ih T w hw lw ⟨p, hp, sp⟩
    refine ⟨prepend v f, prependInj hf (fun i => (tf i).2.symm), ?_, by simp, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hv
      | succ i => simpa using (tf i).1
    · intro i j lt edge
      induction j using Fin.cases with
      | zero => simp only [zeroNat] at lt; omega
      | succ j =>
        induction i using Fin.cases with
        | zero =>
          have eq : f j = w := only _ (tf j) (by simpa using edge)
          have hj : j = 0 := hf (eq.trans first.symm)
          simp only [succNat, zeroNat, hj]
        | succ i =>
          simp only [succNat] at lt ⊢
          have next := ordered i j (by omega) (by simpa only [prependSucc] using edge)
          omega
theorem linearOrder {n : Nat} {R : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      (∀ v, ∃ i, f i = v) ∧ Ordered R f := by
  cases n with
  | zero =>
    exact ⟨fun i => i, fun _ _ e => e, fun v => ⟨v, rfl⟩, fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨v, hv, leaf⟩ := leafIn symm loop acyclic (fun _ => True) ⟨0, trivial⟩
    obtain ⟨f, hf, _, _, ord⟩ :=
      arrangeFrom symm loop acyclic small m (fun _ => True) v hv leaf
        ⟨fun i => i, fun _ _ e => e, fun _ => trivial⟩
    exact ⟨f, hf, full f hf, ord⟩
theorem pathComplement {n : Nat} {R B : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (swap : ∀ a b, a ≠ b → ¬ R a b → B a b)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      (∀ v, ∃ i, f i = v) ∧
      ∀ i j, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → B (f i) (f j) := by
  obtain ⟨f, hf, fullf, ord⟩ := linearOrder symm loop acyclic small
  refine ⟨f, hf, fullf, ?_⟩
  intro i j far
  apply swap _ _ (fun h => (show i ≠ j by omega) (hf h))
  intro edge
  rcases far with lt | gt
  · have bad := ord i j (by omega) edge
    omega
  · have bad := ord j i (by omega) (symm _ _ edge)
    omega
theorem triangleFan {k : Nat} {R B : GraphRel (k+3)} (hk : 3 ≤ k)
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (swap : ∀ a b, a ≠ b → ¬ R a b → B a b)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∃ (v : Fin (k+3)) (f : Fin (k+1) → Fin (k+3)),
      Function.Injective f ∧ ∀ i, B v (f i) ∧ ∃ w, B v w ∧ B (f i) w := by
  obtain ⟨v, _, leaf⟩ := leafIn symm loop acyclic (fun _ => True) ⟨0, trivial⟩
  obtain ⟨p, hp, pv⟩ := skipVertex v
  have skip : ∃ a, ∀ b, R v (p b) → b = a := by
    by_cases h : ∃ a, R v (p a)
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun b hb => hp (leaf _ _ trivial trivial hb ha)⟩
    · exact ⟨0, fun b hb => False.elim (h ⟨b, hb⟩)⟩
  obtain ⟨a, ha⟩ := skip
  obtain ⟨q, hq, qa⟩ := skipVertex a
  let f : Fin (k+1) → Fin (k+3) := fun i => p (q i)
  have hf : Function.Injective f := fun _ _ h => hq (hp h)
  have blue : ∀ i, B v (f i) :=
    fun i => swap _ _ (pv _).symm (fun e => qa i (ha _ e))
  refine ⟨v, f, hf, fun i => ⟨blue _, ?_⟩⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨d, hd, di⟩ := skipVertex i
  have red : ∀ j, R (f i) (f (d j)) := by
    intro j
    apply Classical.byContradiction
    intro hn
    exact bad ⟨f (d j), blue _, swap _ _ (fun eq => di _ (hf eq).symm) hn⟩
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  let z : Fin k := ⟨2, by omega⟩
  have hxy : x ≠ y := by intro h; have e := congrArg Fin.val h; exact (by decide : (0:Nat) ≠ 1) e
  have hxz : x ≠ z := by intro h; have e := congrArg Fin.val h; exact (by decide : (0:Nat) ≠ 2) e
  have hyz : y ≠ z := by intro h; have e := congrArg Fin.val h; exact (by decide : (1:Nat) ≠ 2) e
  exact small ⟨f i, f (d x), f (d y), f (d z), red x, red y, red z,
    fun h => hxy (hd (hf h)), fun h => hxz (hd (hf h)), fun h => hyz (hd (hf h))⟩
theorem zeroSaving
    (Graph : Nat → Type)
    (A : ∀ n, Graph n → GraphRel n)
    (C : ∀ n, Graph n → Graph n)
    (D : ∀ m, Graph (m+1) → Fin (m+1) → Graph m)
    (r : ∀ n, Graph n → Nat)
    (cd : ∀ m G v, C m (D m G v) = D m (C (m+1) G) v)
    (symm : ∀ n G a b, A n G a b → A n G b a)
    (loop : ∀ n G a, ¬ A n G a a)
    (swap : ∀ n G a b, a ≠ b → ¬ A n G a b → A n (C n G) a b)
    (cycleLaw : ∀ n G, 6 ≤ n → VertexCycle (A n G) → 1 ≤ r n G)
    (clawLaw : ∀ n G, 6 ≤ n → Claw (A n G) → 1 ≤ r n G)
    (seed : ∀ G : Graph 6, (∃ f : Fin 6 → Fin 6, Function.Injective f ∧
      (∀ v, ∃ i, f i = v) ∧ ∀ i j,
        (i.val + 1 < j.val ∨ j.val + 1 < i.val) → A 6 G (f i) (f j)) → 4 ≤ r 6 G)
    (liftLaw : ∀ m G v, 6 ≤ m →
      r m (D m G v) ≤ r (m+1) G ∧
      (r m (D m G v) = r (m+1) G →
        ∀ (a : Nat) (g : Fin a → Fin (m+1)),
        (∀ i j, g i = g j → i = j) →
        (∀ i, A (m+1) G v (g i) ∧ ∃ w, A (m+1) G v w ∧ A (m+1) G (g i) w) →
        a ≤ r (m+1) G)) :
    ∀ n G, 6 ≤ n → r n G = 0 → n ≤ r n (C n G) + 2 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ m ih =>
    intro G hn hz
    have acyclic : ¬ VertexCycle (A (m+1) G) := by
      intro h
      have h' := cycleLaw _ G hn h
      omega
    have small : ¬ Claw (A (m+1) G) := by
      intro h
      have h' := clawLaw _ G hn h
      omega
    by_cases atSix : m = 5
    · subst m
      have h := seed (C 6 G) (pathComplement (symm _ G) (loop _ G)
        (swap _ G) acyclic small)
      change 6 ≤ r 6 (C 6 G) + 2
      omega
    obtain ⟨k, hk⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
    subst m
    obtain ⟨v, f, hf, fan⟩ := triangleFan (k := k) (by omega)
      (symm _ G) (loop _ G) (swap _ G) acyclic small
    have lower := (liftLaw _ G v (by omega)).1
    have red : r _ (D _ G v) = 0 := by omega
    have earlier := ih (D _ G v) (by omega) red
    rw [cd] at earlier
    obtain ⟨mono, flat⟩ := liftLaw _ (C _ G) v (by omega)
    rcases Nat.eq_or_lt_of_le mono with eq | lt
    · have h := flat eq (k+1) f (fun _ _ e => hf e) fan
      omega
    · omega
theorem comparison {M : Type} (n : Nat)
    (S SMP : M → Prop) (count : M → Nat) (infimum : (Nat → Prop) → Nat)
    (below : ∀ (P : Nat → Prop) k, P k → infimum P ≤ k)
    (attained : ∀ P : Nat → Prop, (∃ k, P k) → P (infimum P))
    (witness : ∃ A, S A ∧ SMP A ∧ count A ≤ n) :
    infimum (fun d => ∃ A, S A ∧ count A = d) +
      (n - infimum (fun d => ∃ A, S A ∧ count A = d ∧ SMP A)) ≤ n := by
  let weak : Nat → Prop := fun d => ∃ A, S A ∧ count A = d
  let strong : Nat → Prop := fun d => ∃ A, S A ∧ count A = d ∧ SMP A
  obtain ⟨A, hA, hSMP, size⟩ := witness
  have ha : strong (count A) := ⟨A, hA, rfl, hSMP⟩
  have bound := below strong _ ha
  obtain ⟨B, hB, hcount, _⟩ := attained strong ⟨count A, ha⟩
  have comp := below weak (infimum strong) ⟨B, hB, hcount⟩
  change infimum weak + (n - infimum strong) ≤ n
  omega
end LinearForest
end
section
namespace SixBase
inductive Ix where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr
def row {T : Type} (a b c d e f : T) : Ix → T
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f
def num : Ix → Nat := row 0 1 2 3 4 5
abbrev Mat := Ix → Ix → Int
def prod (A B : Mat) (i j : Ix) : Int :=
  A i .a * B .a j + A i .b * B .b j + A i .c * B .c j +
  A i .d * B .d j + A i .e * B .e j + A i .f * B .f j
abbrev Missing (A : Mat) (n : Nat) (i j : Ix) : Prop :=
  num i < num j ∧ num j < n ∧ A i j = 0
abbrev Edge (A : Mat) (i j : Ix) : Prop :=
  num i < num j ∧ A i j ≠ 0
inductive Test where
  | comm (p q : Ix)
  | traceTwo
def coeff (A S : Mat) (i j : Ix) : Test → Int
  | .comm p q =>
      (if q = j then A p i else 0) + (if q = i then A p j else 0) -
      (if p = i then A j q else 0) - (if p = j then A i q else 0)
  | .traceTwo => S i j + S j i
def lin (A S : Mat) (i j : Ix) : List (Int × Test) → Int
  | [] => 0
  | (k,t) :: ts => k * coeff A S i j t + lin A S i j ts
def Identifies (A S : Mat) (n : Nat) : Prop :=
  ∀ i j, Missing A n i j →
    ∃ (z : Int) (ts : List (Int × Test)), z ≠ 0 ∧
      ∀ u v, Missing A n u v →
        lin A S u v ts = if i = u ∧ j = v then z else 0
structure Cert (A : Mat) (n d : Nat) : Prop where
  range : 1 ≤ n ∧ n ≤ 6
  symmetric : ∀ i j, A i j = A j i
  padded : ∀ i j, n ≤ num j → A i j = 0
  checks : ∃ (S : Mat) (c₀ c₁ c₂ : Int),
    (d = 3 ∨ (d = 2 ∧ c₂ = 0)) ∧
    (∀ i j, prod A A i j = S i j) ∧
    (∀ i j, num i < n → num j < n →
      (if d = 3 then prod A S i j else S i j) =
        (if i = j then c₀ else 0) + c₁ * A i j + c₂ * S i j) ∧
    Identifies A S n
def Transfer {V : Type} (R : V → V → Prop) (s : Nat) : Prop :=
  ∀ {A : Mat} {n d : Nat}, Cert A n d →
    ∀ f : Ix → V, (∀ i j, f i = f j → i = j) →
      (∀ i j, Edge A i j → R (f i) (f j)) → n ≤ s + d
end SixBase
end
section
namespace SixBase
namespace cycleFour
def A : Mat := row
  (row 0 1 0 (-1) 0 0)
  (row 1 0 1 0 0 0)
  (row 0 1 0 1 0 0)
  (row (-1) 0 1 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 2 0 0 0 0 0)
  (row 0 2 0 0 0 0)
  (row 0 0 2 0 0 0)
  (row 0 0 0 2 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .d) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 4 i j →
    (i = .a ∧ j = .c) ∨
    (i = .b ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 4 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨2, [(-1, .comm .a .b), (-1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .b), (1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 4 2 := by
  refine ⟨by decide, ?_, ?_, S, 2, 0, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleFour
namespace bowTie
def A : Mat := row
  (row 0 2 2 2 2 0)
  (row 2 (-4) 1 0 0 0)
  (row 2 1 (-4) 0 0 0)
  (row 2 0 0 4 (-1) 0)
  (row 2 0 0 (-1) 4 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 16 (-6) (-6) 6 6 0)
  (row (-6) 21 (-4) 4 4 0)
  (row (-6) (-4) 21 4 4 0)
  (row 6 4 4 21 (-4) 0)
  (row 6 4 4 (-4) 21 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .d) ∨
    (i = .c ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨20, [(1, .comm .a .b), (1, .comm .a .d), (-2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨20, [(9, .comm .a .b), (-1, .comm .a .d), (2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨20, [(-1, .comm .a .b), (9, .comm .a .d), (2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨20, [(1, .comm .a .b), (10, .comm .a .c), (-9, .comm .a .d), (-2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 3 := by
  refine ⟨by decide, ?_, ?_, S, 0, 25, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end bowTie
namespace cycleSix
def A : Mat := row
  (row 0 1 0 0 0 (-1))
  (row 1 0 1 0 0 0)
  (row 0 1 0 1 0 0)
  (row 0 0 1 0 1 0)
  (row 0 0 0 1 0 1)
  (row (-1) 0 0 0 1 0)
def S : Mat := row
  (row 2 0 1 0 (-1) 0)
  (row 0 2 0 1 0 (-1))
  (row 1 0 2 0 1 0)
  (row 0 1 0 2 0 1)
  (row (-1) 0 1 0 2 0)
  (row 0 (-1) 0 1 0 2)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .f) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) ∨
    (i = .d ∧ j = .e) ∨
    (i = .e ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 6 i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .b ∧ j = .f) ∨
    (i = .c ∧ j = .e) ∨
    (i = .c ∧ j = .f) ∨
    (i = .d ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 6 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨12, [(-6, .comm .a .b), (2, .comm .a .d), (-6, .comm .a .f), (6, .comm .b .c), (-2, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (-1, .comm .a .e), (-1, .comm .b .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (-2, .comm .a .d), (-6, .comm .a .f), (-6, .comm .b .c), (2, .comm .b .e), (-1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (2, .comm .a .d), (-6, .comm .a .f), (-6, .comm .b .c), (-2, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (1, .comm .a .e), (-1, .comm .b .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (-2, .comm .a .d), (6, .comm .a .f), (-6, .comm .b .c), (2, .comm .b .e), (-1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (2, .comm .a .d), (6, .comm .a .f), (-6, .comm .b .c), (10, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (1, .comm .a .e), (1, .comm .b .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(6, .comm .a .b), (-10, .comm .a .d), (6, .comm .a .f), (-6, .comm .b .c), (-2, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 6 3 := by
  refine ⟨by decide, ?_, ?_, S, 0, 3, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleSix
namespace kMinusIncident
def A : Mat := row
  (row 1 0 0 3 3 0)
  (row 0 1 4 1 (-1) 0)
  (row 0 4 16 4 (-4) 0)
  (row 3 1 4 10 8 0)
  (row 3 (-1) (-4) 8 10 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 19 0 0 57 57 0)
  (row 0 19 76 19 (-19) 0)
  (row 0 76 304 76 (-76) 0)
  (row 57 19 76 190 152 0)
  (row 57 (-19) (-76) 152 190 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .d) ∨
    (i = .c ∧ j = .e) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨16, [(15, .comm .a .b), (-4, .comm .a .c)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨4, [(-1, .comm .a .b)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 2 := by
  refine ⟨by decide, ?_, ?_, S, 0, 19, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end kMinusIncident
namespace kMinusSeparate
def A : Mat := row
  (row 1 0 1 2 3 0)
  (row 0 9 3 (-6) 3 0)
  (row 1 3 2 0 4 0)
  (row 2 (-6) 0 8 4 0)
  (row 3 3 4 4 10 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 15 0 15 30 45 0)
  (row 0 135 45 (-90) 45 0)
  (row 15 45 30 0 60 0)
  (row 30 (-90) 0 120 60 0)
  (row 45 45 60 60 150 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .e) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .a ∧ j = .b) ∨
    (i = .c ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨8, [(-1, .comm .a .b)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨16, [(-3, .comm .a .b), (8, .comm .a .c)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 2 := by
  refine ⟨by decide, ?_, ?_, S, 0, 15, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end kMinusSeparate
namespace star
def A : Mat := row
  (row 0 1 1 1 0 0)
  (row 1 0 0 0 0 0)
  (row 1 0 0 0 0 0)
  (row 1 0 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 3 0 0 0 0 0)
  (row 0 1 1 1 0 0)
  (row 0 1 1 1 0 0)
  (row 0 1 1 1 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 4 i j →
    (i = .b ∧ j = .c) ∨
    (i = .b ∧ j = .d) ∨
    (i = .c ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 4 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨2, [(1, .comm .a .b), (1, .comm .a .c), (-1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(1, .comm .a .b), (-1, .comm .a .c), (1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .b), (1, .comm .a .c), (1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 4 3 := by
  refine ⟨by decide, ?_, ?_, S, 0, 3, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end star
namespace cycleThree
def A : Mat := row
  (row 0 1 1 0 0 0)
  (row 1 0 1 0 0 0)
  (row 1 1 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 2 1 1 0 0 0)
  (row 1 2 1 0 0 0)
  (row 1 1 2 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) ∨
    (i = .b ∧ j = .c) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 3 i j →
    False := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 3 := by
  intro i j h
  exact False.elim (missing i j h)
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 3 2 := by
  refine ⟨by decide, ?_, ?_, S, 2, 1, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleThree
namespace cycleFive
def A : Mat := row
  (row 0 1 0 0 1 0)
  (row 1 0 1 0 0 0)
  (row 0 1 0 1 0 0)
  (row 0 0 1 0 1 0)
  (row 1 0 0 1 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 2 0 1 1 0 0)
  (row 0 2 0 1 1 0)
  (row 1 0 2 0 1 0)
  (row 1 1 0 2 0 0)
  (row 0 1 1 0 2 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨10, [(-6, .comm .a .b), (-2, .comm .a .c), (-2, .comm .a .d), (4, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(4, .comm .a .b), (-2, .comm .a .c), (-2, .comm .a .d), (-6, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(-6, .comm .a .b), (-2, .comm .a .c), (8, .comm .a .d), (4, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(4, .comm .a .b), (-2, .comm .a .c), (-2, .comm .a .d), (4, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(4, .comm .a .b), (8, .comm .a .c), (-2, .comm .a .d), (-6, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 3 := by
  refine ⟨by decide, ?_, ?_, S, (-2), 3, 1, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleFive
namespace antiPath
def A : Mat := row
  (row 2 0 2 2 (-2) 3)
  (row 0 (-2) 0 (-4) (-1) 2)
  (row 2 0 (-1) 0 4 2)
  (row 2 (-4) 0 1 0 (-2))
  (row (-2) (-1) 4 0 2 0)
  (row 3 2 2 (-2) 0 (-2))
def S : Mat := row
  (row 25 0 0 0 0 0)
  (row 0 25 0 0 0 0)
  (row 0 0 25 0 0 0)
  (row 0 0 0 25 0 0)
  (row 0 0 0 0 25 0)
  (row 0 0 0 0 0 25)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .a ∧ j = .f) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .b ∧ j = .f) ∨
    (i = .c ∧ j = .e) ∨
    (i = .c ∧ j = .f) ∨
    (i = .d ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 6 i j →
    (i = .a ∧ j = .b) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) ∨
    (i = .d ∧ j = .e) ∨
    (i = .e ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 6 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨4, [(-2, .comm .a .c), (2, .comm .a .d), (2, .comm .a .e), (3, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(1, .comm .a .b), (2, .comm .a .c), (-2, .comm .a .d), (-2, .comm .a .e), (-3, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(1, .comm .a .c)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (1, .comm .a .d), (2, .comm .a .e), (3, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨4, [(2, .comm .a .c), (-2, .comm .a .d), (-2, .comm .a .e), (-5, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 6 2 := by
  refine ⟨by decide, ?_, ?_, S, 25, 0, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end antiPath
end SixBase
end
section
namespace SixVertex
variable {V : Type} {R : V → V → Prop} {s t : Nat}
structure Distinct (a b c d e f : V) : Prop where
  neab : a ≠ b
  neac : a ≠ c
  nead : a ≠ d
  neae : a ≠ e
  neaf : a ≠ f
  nebc : b ≠ c
  nebd : b ≠ d
  nebe : b ≠ e
  nebf : b ≠ f
  necd : c ≠ d
  nece : c ≠ e
  necf : c ≠ f
  nede : d ≠ e
  nedf : d ≠ f
  neef : e ≠ f
structure Tests (R : V → V → Prop) (s t : Nat) : Prop where
  rev : ∀ {a b : V}, R a b → R b a
  redFour : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d a → 2 ≤ s
  redBow : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c a → R a d → R d e → R e a → 2 ≤ s
  blueSix : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a b → ¬ R b c → ¬ R c d → ¬ R d e → ¬ R e f → ¬ R f a → 3 ≤ t
  blueIncident : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a d → ¬ R a e → ¬ R b c → ¬ R b d → ¬ R b e → ¬ R c d → ¬ R c e → ¬ R d e → 3 ≤ t
  blueSeparate : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a c → ¬ R a d → ¬ R a e → ¬ R b c → ¬ R b d → ¬ R b e → ¬ R c e → ¬ R d e → 3 ≤ t
theorem Tests.revn (w : Tests R s t) {a b : V} (n : ¬ R a b) : ¬ R b a :=
  fun e => n (w.rev e)
namespace Distinct
variable {a b c d e f : V} (h : Distinct a b c d e f)
include h
theorem swap0 : Distinct b a c d e f :=
  ⟨(Ne.symm h.neab),h.nebc,h.nebd,h.nebe,h.nebf,h.neac,h.nead,h.neae,h.neaf,h.necd,h.nece,h.necf,h.nede,h.nedf,h.neef⟩
theorem swap1 : Distinct a c b d e f :=
  ⟨h.neac,h.neab,h.nead,h.neae,h.neaf,(Ne.symm h.nebc),h.necd,h.nece,h.necf,h.nebd,h.nebe,h.nebf,h.nede,h.nedf,h.neef⟩
theorem swap2 : Distinct a b d c e f :=
  ⟨h.neab,h.nead,h.neac,h.neae,h.neaf,h.nebd,h.nebc,h.nebe,h.nebf,(Ne.symm h.necd),h.nede,h.nedf,h.nece,h.necf,h.neef⟩
theorem swap3 : Distinct a b c e d f :=
  ⟨h.neab,h.neac,h.neae,h.nead,h.neaf,h.nebc,h.nebe,h.nebd,h.nebf,h.nece,h.necd,h.necf,(Ne.symm h.nede),h.neef,h.nedf⟩
theorem swap4 : Distinct a b c d f e :=
  ⟨h.neab,h.neac,h.nead,h.neaf,h.neae,h.nebc,h.nebd,h.nebf,h.nebe,h.necd,h.necf,h.nece,h.nedf,h.nede,(Ne.symm h.neef)⟩
end Distinct
section
variable (w : Tests R s t) {a b c d e f : V} (h : Distinct a b c d e f)
include w h
private theorem k0 (ab:R a b) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) (df:¬R d f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redFour a b f e c d h.swap4.swap3.swap2.swap4.swap3 ab bf (w.rev ef) (w.rev ae)))
    (fun ef => Or.inr (w.blueIncident b c f d e a h.swap0.swap1.swap4.swap3.swap2.swap3.swap4 bd be cf cd ce (w.revn df) (w.revn ef) de))
private theorem k1 (ab:R a b) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun df:R d f => Or.inl (w.redFour a b f d c e h.swap4.swap3.swap2.swap3 ab bf (w.rev df) (w.rev ad)))
    (fun df => k0 w h ab ae bd be bf cd ce cf de df)
private theorem k2 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redBow a b c d e f h ab bc (w.rev ac) ad de (w.rev ae)))
    (fun de => k1 w h ab ad ae bd be bf cd ce cf de)
private theorem k3 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redFour a b f c d e h.swap4.swap3.swap2 ab bf (w.rev cf) (w.rev ac)))
    (fun cf => k2 w h ab ac ad ae bc bd be bf cd ce cf)
private theorem k4 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => Or.inl (w.redFour a b c e d f h.swap3 ab bc ce (w.rev ae)))
    (fun ce => k3 w h ab ac ad ae bc bd be bf cd ce)
private theorem k5 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k4 w h ab ac ad ae bc bd be bf cd)
private theorem k6 (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) (df:R d f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redFour a d f e b c h.swap2.swap1.swap4.swap3.swap2.swap4.swap3 ad df (w.rev ef) (w.rev ae)))
    (fun ef => Or.inr (w.blueSeparate b c d f e a h.swap0.swap1.swap2.swap4.swap3.swap4 bd bf be cd cf ce de (w.revn ef)))
private theorem k7 (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun df:R d f => k6 w h ad ae bd be bf cd ce cf de df)
    (fun df => Or.inr (w.blueSeparate b c e f d a h.swap0.swap1.swap3.swap2.swap4.swap3.swap4 be bf bd ce cf cd (w.revn de) (w.revn df)))
private theorem k8 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redBow a b c d e f h ab bc (w.rev ac) ad de (w.rev ae)))
    (fun de => k7 w h ad ae bd be bf cd ce cf de)
private theorem k9 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k5 w h.swap1 ac ab ad ae (w.rev bc) cd ce cf)
    (fun cf => k8 w h ab ac ad ae bc bd be bf cd ce cf)
private theorem k10 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => Or.inl (w.redFour a b c e d f h.swap3 ab bc ce (w.rev ae)))
    (fun ce => k9 w h ab ac ad ae bc bd be bf cd ce)
private theorem k11 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k10 w h ab ac ad ae bc bd be bf cd)
private theorem k12 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k5 w h ab ac ad ae bc bd be bf)
    (fun bf => k11 w h ab ac ad ae bc bd be bf)
private theorem k13 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => Or.inl (w.redFour a c b e d f h.swap1.swap3 ac (w.rev bc) be (w.rev ae)))
    (fun be => k12 w h ab ac ad ae bc bd be)
private theorem k14 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => Or.inl (w.redFour a c b d e f h.swap1 ac (w.rev bc) bd (w.rev ad)))
    (fun bd => k13 w h ab ac ad ae bc bd)
private theorem k15 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => k14 w h.swap2.swap1.swap3.swap2 ad ae ab ac de)
    (fun de => k1 w h ab ad ae bd be bf cd ce cf de)
private theorem k16 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redFour a b f c d e h.swap4.swap3.swap2 ab bf (w.rev cf) (w.rev ac)))
    (fun cf => k15 w h ab ac ad ae bd be bf cd ce cf)
private theorem k17 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k14 w h.swap1.swap3.swap2 ac ae ab ad ce)
    (fun ce => k16 w h ab ac ad ae bd be bf cd ce)
private theorem k18 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k14 w h.swap1.swap2 ac ad ab ae cd)
    (fun cd => k17 w h ab ac ad ae bd be bf cd)
private theorem k19 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => k14 w h.swap2.swap1.swap3.swap2 ad ae ab ac de)
    (fun de => Or.inr (w.blueIncident f d e b c a h.swap4.swap3.swap2.swap1.swap0.swap3.swap2.swap1.swap4.swap3.swap2.swap3.swap4 (w.revn bf) (w.revn cf) de (w.revn bd) (w.revn cd) (w.revn be) (w.revn ce) bc))
private theorem k20 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k18 w h.swap1 ac ab ad ae cd ce cf)
    (fun cf => k19 w h ab ac ad ae bc bd be bf cd ce cf)
private theorem k21 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k14 w h.swap1.swap3.swap2 ac ae ab ad ce)
    (fun ce => k20 w h ab ac ad ae bc bd be bf cd ce)
private theorem k22 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k14 w h.swap1.swap2 ac ad ab ae cd)
    (fun cd => k21 w h ab ac ad ae bc bd be bf cd)
private theorem k23 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k18 w h ab ac ad ae bd be bf)
    (fun bf => k22 w h ab ac ad ae bc bd be bf)
private theorem k24 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k14 w h.swap3.swap2 ab ae ac ad be)
    (fun be => k23 w h ab ac ad ae bc bd be)
private theorem k25 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k14 w h.swap2 ab ad ac ae bd)
    (fun bd => k24 w h ab ac ad ae bc bd)
private theorem k26 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k14 w h ab ac ad ae bc)
    (fun bc => k25 w h ab ac ad ae bc)
private theorem k27 (ab:R a b) (ac:R a c) (ae:¬R a e) (af:¬R a f) (bd:¬R b d) (be:R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => Or.inl (w.redFour a b e c d f h.swap3.swap2 ab be (w.rev ce) (w.rev ac)))
    (fun ce => Or.inr (w.blueSix a e c d b f h.swap3.swap2.swap1.swap2.swap3 ae (w.revn ce) cd (w.revn bd) bf (w.revn af)))
private theorem k28 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (be:R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k27 w h ab ac ae af bd be bf cd)
private theorem k29 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (be:R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k26 w h.swap0.swap3.swap4 (w.rev ab) bc be bf)
    (fun bf => k28 w h ab ac ad ae af bc bd be bf)
private theorem k30 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k29 w h.swap1 ac ab ad ae af (w.rev bc) cd ce)
    (fun ce => Or.inr (w.blueSix a e c d b f h.swap3.swap2.swap1.swap2.swap3 ae (w.revn ce) cd (w.revn bd) bf (w.revn af)))
private theorem k31 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k30 w h ab ac ad ae af bc bd bf cd)
private theorem k32 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k29 w h ab ac ad ae af bc bd be)
    (fun be => k31 w h.swap4 ab ac ad af ae bc bd be)
private theorem k33 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => Or.inl (w.redFour a c b d e f h.swap1 ac (w.rev bc) bd (w.rev ad)))
    (fun bd => k32 w h ab ac ad ae af bc bd)
private theorem k34 (ab:R a b) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:R b e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redFour a b e d c f h.swap3.swap2.swap3 ab be (w.rev de) (w.rev ad)))
    (fun de => Or.inr (w.blueSix a e d b c f h.swap3.swap2.swap1.swap3.swap2 ae (w.revn de) (w.revn bd) bc cf (w.revn af)))
private theorem k35 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:R b e) (bf:R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redFour a b f c d e h.swap4.swap3.swap2 ab bf (w.rev cf) (w.rev ac)))
    (fun cf => k34 w h ab ad ae af bc bd be cf)
private theorem k36 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (be:R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k33 w h.swap1.swap2 ac ad ab ae af cd)
    (fun cd => k27 w h.swap2 ab ad ae af bc be bf (w.revn cd))
private theorem k37 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k35 w h ab ac ad ae af bc bd be bf)
    (fun bf => k36 w h ab ac ad ae af bc be bf)
private theorem k38 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k37 w h.swap1 ac ab ad ae af (w.revn bc) cd ce)
    (fun ce => Or.inr (w.blueSix a e c d b f h.swap3.swap2.swap1.swap2.swap3 ae (w.revn ce) cd (w.revn bd) bf (w.revn af)))
private theorem k39 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k33 w h.swap1.swap2 ac ad ab ae af cd)
    (fun cd => k38 w h ab ac ad ae af bc bd bf cd)
private theorem k40 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k37 w h ab ac ad ae af bc bd be)
    (fun be => k39 w h.swap4 ab ac ad af ae bc bd be)
private theorem k41 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k32 w h.swap2 ab ad ac ae af bd bc)
    (fun bd => k40 w h ab ac ad ae af bc bd)
private theorem k42 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k33 w h ab ac ad ae af bc)
    (fun bc => k41 w h ab ac ad ae af bc)
private theorem k43 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun af:R a f => k26 w h.swap4 ab ac ad af)
    (fun af => k42 w h ab ac ad ae af)
private theorem k44 (ab:R a b) (ac:R a c) (ad:R a d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ae:R a e => k26 w h ab ac ad ae)
    (fun ae => k43 w h ab ac ad ae)
private theorem k45 (ac:R a c) (ad:¬R a d) (af:¬R a f) (bc:R b c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k44 w h.swap1.swap0.swap3 (w.rev ac) (w.rev bc) ce)
    (fun ce => Or.inr (w.blueSix a d c e b f h.swap2.swap1.swap2.swap3 ad (w.revn cd) ce (w.revn be) bf (w.revn af)))
private theorem k46 (ac:R a c) (ad:¬R a d) (af:¬R a f) (bc:R b c) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k44 w h.swap1.swap0 (w.rev ac) (w.rev bc) cd)
    (fun cd => k45 w h ac ad af bc be bf cd)
private theorem k47 (ab:R a b) (ac:R a c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k44 w h.swap1.swap0.swap3.swap2.swap4.swap3 (w.rev ac) ce cf)
    (fun cf => k46 w h.swap0.swap1.swap3 (w.rev ab) be bf (w.rev ac) cd cf)
private theorem k48 (ab:R a b) (ac:R a c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k47 w h ab ac be bf cd ce)
    (fun ce => k47 w h.swap1.swap4.swap3 ac ab cd ce bf bd)
private theorem k49 (ab:R a b) (ac:R a c) (bd:R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b d c e f h.swap2 ab bd (w.rev cd) (w.rev ac)))
    (fun cd => k48 w h ab ac bd be bf cd)
private theorem k50 (ab:R a b) (ac:R a c) (bd:R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k44 w h.swap0.swap2.swap4.swap3 (w.rev ab) bd bf)
    (fun bf => k49 w h ab ac bd be bf)
private theorem k51 (ab:R a b) (ac:R a c) (bd:R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k44 w h.swap0.swap2.swap3 (w.rev ab) bd be)
    (fun be => k50 w h ab ac bd be)
private theorem k52 (ab:R a b) (ac:R a c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k51 w h.swap1.swap3 ac ab ce)
    (fun ce => k46 w h.swap0.swap1.swap4.swap3 (w.rev ab) bf be (w.rev ac) cd ce)
private theorem k53 (ab:R a b) (ac:R a c) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k51 w h.swap1 ac ab cd)
    (fun cd => k52 w h ab ac be bf cd)
private theorem k54 (ab:R a b) (ac:R a c) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k51 w h.swap4.swap3 ab ac bf)
    (fun bf => k53 w h ab ac be bf)
private theorem k55 (ab:R a b) (ac:R a c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k51 w h.swap3 ab ac be)
    (fun be => k54 w h ab ac be)
private theorem k56 (ad:¬R a d) (ae:¬R a e) (bd:¬R b d) (bf:¬R b f) (cd:R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k55 w h.swap1.swap0.swap2.swap1.swap4.swap3.swap2 cd cf)
    (fun cf => Or.inr (w.blueSix a d b f c e h.swap2.swap1.swap4.swap3 ad (w.revn bd) bf (w.revn cf) ce (w.revn ae)))
private theorem k57 (ad:¬R a d) (ae:¬R a e) (bd:¬R b d) (bf:¬R b f) (cd:R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k55 w h.swap1.swap0.swap2.swap1.swap3.swap2 cd ce)
    (fun ce => k56 w h ad ae bd bf cd ce)
private theorem k58 (ad:¬R a d) (af:¬R a f) (bc:¬R b c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k57 w h.swap0.swap2.swap1.swap3.swap2.swap3.swap4 bc bf (w.revn cd) (w.revn ad) (w.rev ce))
    (fun ce => Or.inr (w.blueSix a d c e b f h.swap2.swap1.swap2.swap3 ad (w.revn cd) ce (w.revn be) bf (w.revn af)))
private theorem k59 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k57 w h ad ae bd bf cd)
    (fun cd => k58 w h ad af bc be bf cd)
private theorem k60 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k55 w h.swap0.swap4.swap3.swap2 (w.rev ab) bf)
    (fun bf => k59 w h ad ae af bc bd be bf)
private theorem k61 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k55 w h.swap0.swap3.swap2 (w.rev ab) be)
    (fun be => k60 w h ab ad ae af bc bd be)
private theorem k62 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k55 w h.swap0.swap2 (w.rev ab) bd)
    (fun bd => k61 w h ab ad ae af bc bd)
private theorem k63 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k55 w h.swap0 (w.rev ab) bc)
    (fun bc => k62 w h ab ad ae af bc)
private theorem k64 (ab:R a b) (ad:¬R a d) (ae:¬R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun af:R a f => k55 w h.swap4.swap3.swap2 ab af)
    (fun af => k63 w h ab ad ae af)
private theorem k65 (ab:R a b) (ad:¬R a d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ae:R a e => k55 w h.swap3.swap2 ab ae)
    (fun ae => k64 w h ab ad ae)
private theorem k66 (ab:R a b) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ad:R a d => k55 w h.swap2 ab ad)
    (fun ad => k65 w h ab ad)
private theorem k67 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k66 w h.swap0.swap3.swap2.swap1 be)
    (fun be => k59 w h.swap0.swap4.swap3.swap2 bc bd be af ac ad ae)
private theorem k68 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k66 w h.swap0.swap2.swap1 bd)
    (fun bd => k67 w h ac ad ae af bc bd)
private theorem k69 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k66 w h.swap0.swap1 bc)
    (fun bc => k68 w h ac ad ae af bc)
private theorem k70 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun af:R a f => k66 w h.swap4.swap3.swap2.swap1 af)
    (fun af => k69 w h ac ad ae af)
private theorem k71 (ab:¬R a b) (ac:¬R a c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ad:R a d => k64 w h.swap2.swap1.swap3.swap2 ad ab ac)
    (fun ad => k70 w h.swap3.swap2.swap1 ab ac ad)
private theorem k72 (ab:¬R a b) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ac:R a c => k65 w h.swap1.swap2 ac ab)
    (fun ac => k71 w h ab ac)
private theorem k73  : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ab:R a b => k66 w h ab)
    (fun ab => k72 w h ab)
end
theorem six_vertex (w : Tests R s t) (a b c d e f : V) (h : Distinct a b c d e f) : 2 ≤ s ∨ 3 ≤ t := k73 w h
end SixVertex
end
section
namespace SixZero
open SixVertex
variable {V : Type} {R : V → V → Prop} {s t : Nat}
structure Tests (R : V → V → Prop) (s t : Nat) : Prop where
  rev : ∀ {a b : V}, R a b → R b a
  redStar : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R a c → R a d → 1 ≤ s
  redCycle3 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c a → 1 ≤ s
  redCycle4 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d a → 1 ≤ s
  redCycle5 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d e → R e a → 1 ≤ s
  redCycle6 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d e → R e f → R f a → 1 ≤ s
  blueAntiPath : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a c → ¬ R a d → ¬ R a e → ¬ R a f → ¬ R b d → ¬ R b e → ¬ R b f → ¬ R c e → ¬ R c f → ¬ R d f → 4 ≤ t
theorem Tests.revn (w : Tests R s t) {a b : V} (n : ¬ R a b) : ¬ R b a :=
  fun e => n (w.rev e)
section
variable (w : Tests R s t) {a b c d e f : V} (h : Distinct a b c d e f)
include w h
private theorem k0 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) (cf:¬R c f) (de:¬R d e) (df:R d f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redCycle6 b a c e f d h.swap0.swap3.swap4 (w.rev ab) ac ce ef (w.rev df) (w.rev bd)))
    (fun ef => Or.inr (w.blueAntiPath e c a b d f h.swap3.swap2.swap1.swap0.swap2.swap1 (w.revn ae) (w.revn be) (w.revn de) ef (w.revn bc) cd cf ad af bf))
private theorem k1 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) (cf:¬R c f) (de:¬R d e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun df:R d f => k0 w h ab ac ad ae af bc bd be bf cd ce cf de df)
    (fun df => Or.inr (w.blueAntiPath d b a c e f h.swap2.swap1.swap0.swap1 (w.revn ad) (w.revn cd) de df bc be bf ae af cf))
private theorem k2 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redCycle5 a b d e c f h.swap2.swap3 ab bd de (w.rev ce) (w.rev ac)))
    (fun de => k1 w h ab ac ad ae af bc bd be bf cd ce cf de)
private theorem k3 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redStar c a e f b d h.swap1.swap0.swap3.swap2.swap4.swap3 (w.rev ac) ce cf))
    (fun cf => k2 w h ab ac ad ae af bc bd be bf cd ce cf)
private theorem k4 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => k3 w h.swap0.swap2 (w.rev ab) bd bc be bf ad ac ae af (w.revn cd) de)
    (fun de => Or.inr (w.blueAntiPath c a b d f e h.swap1.swap0.swap4 (w.revn bc) cd cf ce ad af ae bf be de))
private theorem k5 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k2 w h.swap4 ab ac ad af ae bc bd bf be cd cf ce)
    (fun cf => k4 w h ab ac ad ae af bc bd be bf cd ce cf)
private theorem k6 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k3 w h ab ac ad ae af bc bd be bf cd ce)
    (fun ce => k5 w h ab ac ad ae af bc bd be bf cd ce)
private theorem k7 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redCycle4 a b d c e f h.swap2 ab bd (w.rev cd) (w.rev ac)))
    (fun cd => k6 w h ab ac ad ae af bc bd be bf cd)
private theorem k8 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bf:R b f => Or.inl (w.redStar b a d f c e h.swap0.swap2.swap4.swap3 (w.rev ab) bd bf))
    (fun bf => k7 w h ab ac ad ae af bc bd be bf)
private theorem k9 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => Or.inl (w.redStar b a d e c f h.swap0.swap2.swap3 (w.rev ab) bd be))
    (fun be => k8 w h ab ac ad ae af bc bd be)
private theorem k10 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:R d e) (df:R d f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redCycle3 d e f a b c h.swap2.swap1.swap0.swap3.swap2.swap1.swap4.swap3.swap2 de ef (w.rev df)))
    (fun ef => Or.inr (w.blueAntiPath c a b e d f h.swap1.swap0.swap3 (w.revn bc) ce cd cf ae ad af bd bf ef))
private theorem k11 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:R d e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun df:R d f => k10 w h ad ae af bc bd bf cd ce cf de df)
    (fun df => Or.inr (w.blueAntiPath c a b d e f h.swap1.swap0 (w.revn bc) cd ce cf ad ae af be bf df))
private theorem k12 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => k11 w h ad ae af bc bd be bf cd ce cf de)
    (fun de => Or.inr (w.blueAntiPath c a b d f e h.swap1.swap0.swap4 (w.revn bc) cd cf ce ad af ae bf be de))
private theorem k13 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k4 w h.swap1.swap4.swap3 ac ab af ad ae (w.revn bc) cf cd ce bf bd be)
    (fun cf => k12 w h ad ae af bc bd be bf cd ce cf)
private theorem k14 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k9 w h.swap1.swap3 ac ab ae ad af (w.revn bc) ce)
    (fun ce => k13 w h ab ac ad ae af bc bd be bf cd ce)
private theorem k15 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cd:R c d => k9 w h.swap1 ac ab ad ae af (w.revn bc) cd)
    (fun cd => k14 w h ab ac ad ae af bc bd be bf cd)
private theorem k16 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bf:R b f => k7 w h.swap4.swap3 ab ac af ad ae bc bf bd be)
    (fun bf => k15 w h ab ac ad ae af bc bd be bf)
private theorem k17 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => k8 w h.swap3 ab ac ae ad af bc be bd)
    (fun be => k16 w h ab ac ad ae af bc bd be)
private theorem k18 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bd:R b d => k9 w h ab ac ad ae af bc bd)
    (fun bd => k17 w h ab ac ad ae af bc bd)
private theorem k19 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bc:R b c => Or.inl (w.redCycle3 a b c d e f h ab bc (w.rev ac)))
    (fun bc => k18 w h ab ac ad ae af bc)
private theorem k20 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun af:R a f => Or.inl (w.redStar a b c f d e h.swap4.swap3 ab ac af))
    (fun af => k19 w h ab ac ad ae af)
private theorem k21 (ab:R a b) (ac:R a c) (ad:¬R a d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ae:R a e => Or.inl (w.redStar a b c e d f h.swap3 ab ac ae))
    (fun ae => k20 w h ab ac ad ae)
private theorem k22 (ab:R a b) (ac:R a c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ad:R a d => Or.inl (w.redStar a b c d e f h ab ac ad))
    (fun ad => k21 w h ab ac ad)
private theorem k23 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:R c d) (ce:¬R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => k22 w h.swap2.swap1.swap0.swap2.swap1.swap3.swap2 (w.rev cd) de)
    (fun de => Or.inr (w.blueAntiPath b a c d f e h.swap0.swap4 bc bd bf be ad af ae cf ce de))
private theorem k24 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k22 w h.swap1.swap0.swap2.swap1.swap4.swap3.swap2 cd cf)
    (fun cf => k23 w h ad ae af bc bd be bf cd ce cf)
private theorem k25 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k22 w h.swap1.swap0.swap2.swap1.swap3.swap2 cd ce)
    (fun ce => k24 w h ad ae af bc bd be bf cd ce)
private theorem k26 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k25 w h.swap4.swap3 af ad ae bc bf bd be cf)
    (fun cf => k12 w h ad ae af bc bd be bf cd ce cf)
private theorem k27 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k25 w h.swap3 ae ad af bc be bd bf ce)
    (fun ce => k26 w h ad ae af bc bd be bf cd ce)
private theorem k28 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cd:R c d => k25 w h ad ae af bc bd be bf cd)
    (fun cd => k27 w h ad ae af bc bd be bf cd)
private theorem k29 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bf:R b f => k15 w h.swap0.swap4.swap3.swap2 (w.rev ab) bf bc bd be af ac ad ae)
    (fun bf => k28 w h ad ae af bc bd be bf)
private theorem k30 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => k22 w h.swap0.swap3.swap2 (w.rev ab) be)
    (fun be => k29 w h ab ac ad ae af bc bd be)
private theorem k31 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bd:R b d => k22 w h.swap0.swap2 (w.rev ab) bd)
    (fun bd => k30 w h ab ac ad ae af bc bd)
private theorem k32 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bc:R b c => k22 w h.swap0 (w.rev ab) bc)
    (fun bc => k31 w h ab ac ad ae af bc)
private theorem k33 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun af:R a f => k19 w h.swap4.swap3.swap2 ab af ac ad ae)
    (fun af => k32 w h ab ac ad ae af)
private theorem k34 (ab:R a b) (ac:¬R a c) (ad:¬R a d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ae:R a e => k20 w h.swap3.swap2 ab ae ac ad)
    (fun ae => k33 w h ab ac ad ae)
private theorem k35 (ab:R a b) (ac:¬R a c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ad:R a d => k21 w h.swap2 ab ad ac)
    (fun ad => k34 w h ab ac ad)
private theorem k36 (ab:R a b) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ac:R a c => k22 w h ab ac)
    (fun ac => k35 w h ab ac)
private theorem k37 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => k36 w h.swap0.swap3.swap2.swap1 be)
    (fun be => k28 w h.swap0.swap4.swap3.swap2 bc bd be af ac ad ae)
private theorem k38 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bd:R b d => k36 w h.swap0.swap2.swap1 bd)
    (fun bd => k37 w h ac ad ae af bc bd)
private theorem k39 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bc:R b c => k36 w h.swap0.swap1 bc)
    (fun bc => k38 w h ac ad ae af bc)
private theorem k40 (ab:¬R a b) (ac:¬R a c) (ad:¬R a d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ae:R a e => k33 w h.swap3.swap2.swap1 ae ab ac ad)
    (fun ae => k39 w h.swap4.swap3.swap2.swap1 ab ac ad ae)
private theorem k41 (ab:¬R a b) (ac:¬R a c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ad:R a d => k34 w h.swap2.swap1 ad ab ac)
    (fun ad => k40 w h ab ac ad)
private theorem k42 (ab:¬R a b) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ac:R a c => k35 w h.swap1 ac ab)
    (fun ac => k41 w h ab ac)
private theorem k43  : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ab:R a b => k36 w h ab)
    (fun ab => k42 w h ab)
end
theorem six_vertex (w : Tests R s t) (a b c d e f : V) (h : Distinct a b c d e f) : 1 ≤ s ∨ 4 ≤ t := k43 w h
end SixZero
end
section
namespace SixBase
open SixVertex
variable {V : Type} {R B : V → V → Prop} {s t : Nat}
def Symm (R : V → V → Prop) : Prop :=
  ∀ {x y}, R x y → R y x
def Complement (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ R x y
private theorem injective {a b c d e f : V} (h : Distinct a b c d e f) :
    ∀ i j, row a b c d e f i = row a b c d e f j → i = j := by
  intro i j
  cases i <;> cases j
  · exact fun _ => rfl
  · exact fun he => False.elim (h.neab he)
  · exact fun he => False.elim (h.neac he)
  · exact fun he => False.elim (h.nead he)
  · exact fun he => False.elim (h.neae he)
  · exact fun he => False.elim (h.neaf he)
  · exact fun he => False.elim ((Ne.symm h.neab) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.nebc he)
  · exact fun he => False.elim (h.nebd he)
  · exact fun he => False.elim (h.nebe he)
  · exact fun he => False.elim (h.nebf he)
  · exact fun he => False.elim ((Ne.symm h.neac) he)
  · exact fun he => False.elim ((Ne.symm h.nebc) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.necd he)
  · exact fun he => False.elim (h.nece he)
  · exact fun he => False.elim (h.necf he)
  · exact fun he => False.elim ((Ne.symm h.nead) he)
  · exact fun he => False.elim ((Ne.symm h.nebd) he)
  · exact fun he => False.elim ((Ne.symm h.necd) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.nede he)
  · exact fun he => False.elim (h.nedf he)
  · exact fun he => False.elim ((Ne.symm h.neae) he)
  · exact fun he => False.elim ((Ne.symm h.nebe) he)
  · exact fun he => False.elim ((Ne.symm h.nece) he)
  · exact fun he => False.elim ((Ne.symm h.nede) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.neef he)
  · exact fun he => False.elim ((Ne.symm h.neaf) he)
  · exact fun he => False.elim ((Ne.symm h.nebf) he)
  · exact fun he => False.elim ((Ne.symm h.necf) he)
  · exact fun he => False.elim ((Ne.symm h.nedf) he)
  · exact fun he => False.elim ((Ne.symm h.neef) he)
  · exact fun _ => rfl
theorem coreRules (sy : Symm R) (swap : ∀ {x y}, x ≠ y → ¬ R x y → B x y)
    (r : Transfer R s) (blue : Transfer B t) : SixVertex.Tests R s t where
  rev := sy
  redFour := by
    intro a b c d e f h pab pbc pcd pda
    have hs := r cycleFour.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleFour.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pda)
      · exact pbc
      · exact pcd)
    omega
  redBow := by
    intro a b c d e f h pab pbc pca pad pde pea
    have hs := r bowTie.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases bowTie.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pca)
      · exact pad
      · exact (sy pea)
      · exact pbc
      · exact pde)
    omega
  blueSix := by
    intro a b c d e f h pab pbc pcd pde pef pfa
    have hs := blue cycleSix.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleSix.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.neab pab
      · exact swap h.neaf (fun hxy => pfa (sy hxy))
      · exact swap h.nebc pbc
      · exact swap h.necd pcd
      · exact swap h.nede pde
      · exact swap h.neef pef)
    omega
  blueIncident := by
    intro a b c d e f h pad pae pbc pbd pbe pcd pce pde
    have hs := blue kMinusIncident.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases kMinusIncident.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.nead pad
      · exact swap h.neae pae
      · exact swap h.nebc pbc
      · exact swap h.nebd pbd
      · exact swap h.nebe pbe
      · exact swap h.necd pcd
      · exact swap h.nece pce
      · exact swap h.nede pde)
    omega
  blueSeparate := by
    intro a b c d e f h pac pad pae pbc pbd pbe pce pde
    have hs := blue kMinusSeparate.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases kMinusSeparate.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.neac pac
      · exact swap h.nead pad
      · exact swap h.neae pae
      · exact swap h.nebc pbc
      · exact swap h.nebd pbd
      · exact swap h.nebe pbe
      · exact swap h.nece pce
      · exact swap h.nede pde)
    omega
theorem zeroRules (sy : Symm R) (swap : ∀ {x y}, x ≠ y → ¬ R x y → B x y)
    (r : Transfer R s) (blue : Transfer B t) : SixZero.Tests R s t where
  rev := sy
  redStar := by
    intro a b c d e f h pab pac pad
    have hs := r star.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases star.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact pac
      · exact pad)
    omega
  redCycle3 := by
    intro a b c d e f h pab pbc pca
    have hs := r cycleThree.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleThree.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pca)
      · exact pbc)
    omega
  redCycle4 := by
    intro a b c d e f h pab pbc pcd pda
    have hs := r cycleFour.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleFour.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pda)
      · exact pbc
      · exact pcd)
    omega
  redCycle5 := by
    intro a b c d e f h pab pbc pcd pde pea
    have hs := r cycleFive.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleFive.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pea)
      · exact pbc
      · exact pcd
      · exact pde)
    omega
  redCycle6 := by
    intro a b c d e f h pab pbc pcd pde pef pfa
    have hs := r cycleSix.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleSix.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pfa)
      · exact pbc
      · exact pcd
      · exact pde
      · exact pef)
    omega
  blueAntiPath := by
    intro a b c d e f h pac pad pae paf pbd pbe pbf pce pcf pdf
    have hs := blue antiPath.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases antiPath.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.neac pac
      · exact swap h.nead pad
      · exact swap h.neae pae
      · exact swap h.neaf paf
      · exact swap h.nebd pbd
      · exact swap h.nebe pbe
      · exact swap h.nebf pbf
      · exact swap h.nece pce
      · exact swap h.necf pcf
      · exact swap h.nedf pdf)
    omega
theorem total (sy : Symm R) (sr : Transfer R s) (sb : Transfer (Complement R) t)
    {a b c d e f : V} (h : Distinct a b c d e f) : 6 ≤ s + t + 2 := by
  have symB : Symm (Complement R) :=
    fun {_ _} he => ⟨Ne.symm he.1, fun hx => he.2 (sy hx)⟩
  have rb : ∀ {x y}, x ≠ y → ¬ R x y → Complement R x y :=
    fun {_ _} ne neg => ⟨ne,neg⟩
  have br : ∀ {x y}, x ≠ y → ¬ Complement R x y → R x y :=
    fun {_ _} ne neg => Classical.byContradiction fun hxy => neg ⟨ne,hxy⟩
  have hs := SixVertex.six_vertex (coreRules sy rb sr sb) a b c d e f h
  have ht := SixVertex.six_vertex (coreRules symB br sb sr) a b c d e f h
  have us := SixZero.six_vertex (zeroRules sy rb sr sb) a b c d e f h
  have ut := SixZero.six_vertex (zeroRules symB br sb sr) a b c d e f h
  omega
theorem finSix {R : Fin 6 → Fin 6 → Prop} (sy : Symm R)
    (sr : Transfer R s) (sb : Transfer (Complement R) t) : 6 ≤ s + t + 2 :=
  total sy sr sb (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5)
    (by constructor <;> decide)
end SixBase
end
section
namespace SixBase
variable {V : Type} {R : V → V → Prop} {s t : Nat}
def Witness (R : V → V → Prop) (s : Nat) : Prop :=
  s = 0 ∨ ∃ (A : Mat) (n d : Nat) (f : Ix → V), Cert A n d ∧
    (∀ i j, f i = f j → i = j) ∧ (∀ i j, Edge A i j → R (f i) (f j)) ∧
      s + d ≤ n
private theorem maximize (P : Nat → Prop) (p0 : P 0)
    (n : Nat) (bound : ∀ m, P m → m ≤ n) :
    ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
  induction n with
  | zero => exact ⟨0, p0, bound⟩
  | succ n ih =>
    by_cases pn : P (n+1)
    · exact ⟨n+1, pn, bound⟩
    · apply ih
      intro m pm
      have hm := bound m pm
      have ne : m ≠ n+1 := fun e => pn (e ▸ pm)
      omega
theorem best (R : V → V → Prop) : ∃ s, Witness R s ∧ Transfer R s := by
  have bound : ∀ u, Witness R u → u ≤ 6 := by
    rintro u (rfl | ⟨_,_,_,_,cert,_,_,hu⟩)
    · decide
    · have hn := cert.range.2
      omega
  obtain ⟨s, hs, top⟩ := maximize (Witness R) (Or.inl rfl) 6 bound
  refine ⟨s, hs, ?_⟩
  intro A n d cert f inj sub
  by_cases h : d ≤ n
  · have hnd := top (n-d) (Or.inr ⟨A, n, d, f, cert, inj, sub, by omega⟩)
    omega
  · omega
theorem certificates {R : Fin 6 → Fin 6 → Prop} (sy : Symm R) :
    ∃ s t, Witness R s ∧ Witness (Complement R) t ∧ 6 ≤ s + t + 2 := by
  obtain ⟨s,hs,sr⟩ := best R
  obtain ⟨t,ht,sb⟩ := best (Complement R)
  exact ⟨s,t,hs,ht,finSix sy sr sb⟩
theorem Witness.le (h : Witness R s) (trans : Transfer R t) : s ≤ t := by
  rcases h with rfl | ⟨A, n, d, f, cert, inj, sub, hn⟩
  · exact Nat.zero_le _
  · have hx := trans cert f inj sub
    omega
end SixBase
end
section
namespace SixBase
structure Scalars (K : Type) [Zero K] [Add K] where
  scale : Int → K → K
  left : ∀ x : K, 0 + x = x
  right : ∀ x : K, x + 0 = x
  shuffle : ∀ a b c d : K, (a+b)+(c+d) = (a+c)+(b+d)
  scale_zero : ∀ z, scale z 0 = 0
  one_scale : ∀ x, scale 1 x = x
  zero_scale : ∀ x, scale 0 x = 0
  scale_add : ∀ z x y, scale z (x+y) = scale z x + scale z y
  add_scale : ∀ z w x, scale (z+w) x = scale z x + scale w x
  scale_mul : ∀ z w x, scale (z*w) x = scale z (scale w x)
  cancel : ∀ z x, z ≠ 0 → scale z x = 0 → x = 0
abbrev Pair := Ix × Ix
def cells : List Pair :=
  [(.a,.b),(.a,.c),(.a,.d),(.a,.e),(.a,.f),
   (.b,.c),(.b,.d),(.b,.e),(.b,.f),
   (.c,.d),(.c,.e),(.c,.f),
   (.d,.e),(.d,.f),(.e,.f)]
theorem cells_nodup : cells.Nodup := by decide
theorem cells_iff (i j : Ix) : (i,j) ∈ cells ↔ num i < num j := by
  cases i <;> cases j <;> decide
variable {K : Type} [Zero K] [Add K] (m : Scalars K)
def dot (X : Pair → K) (f : Pair → Int) : List Pair → K
  | [] => 0
  | q :: qs => m.scale (f q) (X q) + dot X f qs
private theorem dot_zero (X : Pair → K) (f : Pair → Int) (l : List Pair)
    (h : ∀ q, q ∈ l → f q = 0) : dot m X f l = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [dot, h q (List.Mem.head _), m.zero_scale, m.left]
    exact ih fun p hp => h p (List.Mem.tail _ hp)
private theorem dot_ext (X : Pair → K) (f g : Pair → Int) (l : List Pair)
    (h : ∀ q, q ∈ l → X q ≠ 0 → f q = g q) : dot m X f l = dot m X g l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [dot, dot, ih (fun p hp => h p (List.Mem.tail _ hp))]
    by_cases hz : X q = 0
    · rw [hz, m.scale_zero, m.scale_zero]
    · rw [h q (List.Mem.head _) hz]
theorem dot_linear (X : Pair → K) (f g : Pair → Int) (z : Int) (l : List Pair) :
    dot m X (fun q => z * f q + g q) l =
      m.scale z (dot m X f l) + dot m X g l := by
  induction l with
  | nil =>
    change (0 : K) = m.scale z 0 + 0
    rw [m.scale_zero, m.right]
  | cons q l ih =>
    rw [dot, dot, dot, m.add_scale, m.scale_mul, ih, m.scale_add, m.shuffle]
private theorem dot_delta (X : Pair → K) (p : Pair) (z : Int) (l : List Pair)
    (nd : l.Nodup) (hp : p ∈ l) :
    dot m X (fun q => if p = q then z else 0) l = m.scale z (X p) := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [dot]
    by_cases he : p = q
    · subst q
      rw [if_pos rfl, dot_zero m X _ l (by
        intro q hq
        exact if_neg (fun hpq : p = q => hn (hpq.symm ▸ hq))), m.right]
    · rw [if_neg he, m.zero_scale, m.left]
      exact ih hd ((List.mem_cons.mp hp).resolve_left he)
def EvaluatesToZero (X : Pair → K) (A S : Mat) : Prop :=
  ∀ t, dot m X (fun q => coeff A S q.1 q.2 t) cells = 0
private theorem dot_lin {X : Pair → K} {A S : Mat}
    (h : EvaluatesToZero m X A S) (ts : List (Int × Test)) :
    dot m X (fun q => lin A S q.1 q.2 ts) cells = 0 := by
  induction ts with
  | nil => exact dot_zero m X _ _ (fun _ _ => rfl)
  | cons e ts ih =>
    obtain ⟨z,t⟩ := e
    change dot m X (fun q => z * coeff A S q.1 q.2 t + lin A S q.1 q.2 ts) cells = 0
    rw [dot_linear m X (fun q => coeff A S q.1 q.2 t)
        (fun q => lin A S q.1 q.2 ts) z cells, h t, ih, m.scale_zero, m.right]
theorem Identifies.zeroUpper {A S : Mat} {n : Nat} (cert : Identifies A S n)
    (X : Pair → K) (supp : ∀ p, p ∈ cells → X p ≠ 0 → Missing A n p.1 p.2)
    (eq : EvaluatesToZero m X A S) : ∀ p, p ∈ cells → X p = 0 := by
  intro p hp'
  by_cases xp : X p = 0
  · exact xp
  · have hp := supp p hp' xp
    obtain ⟨z, ts, nz, hts⟩ := cert p.1 p.2 hp
    have ext : dot m X (fun q => lin A S q.1 q.2 ts) cells =
        dot m X (fun q => if p = q then z else 0) cells := by
      apply dot_ext
      intro q hq xq
      rw [hts _ _ (supp q hq xq)]
      by_cases h : p = q
      · subst q
        rw [if_pos ⟨rfl,rfl⟩, if_pos rfl]
      · rw [if_neg (fun e => h (Prod.ext e.1 e.2)), if_neg h]
    apply m.cancel z _ nz
    rw [← dot_delta m X p z cells cells_nodup ((cells_iff p.1 p.2).mpr hp.1),
        ← ext, dot_lin m eq ts]
end SixBase
end
section
namespace SixBase
def vertices : List Ix := [.a,.b,.c,.d,.e,.f]
def square : List Pair := vertices.flatMap (fun i => vertices.map (fun j => (i,j)))
def flip (p : Pair) : Pair := (p.2,p.1)
def arranged : List Pair := (cells ++ cells.map flip) ++ vertices.map (fun i => (i,i))
set_option maxHeartbeats 1600000 in
theorem rearrange : square.Perm arranged := by
  apply (List.perm_ext_iff_of_nodup (by decide : square.Nodup)
    (by decide : arranged.Nodup)).mpr
  rintro ⟨i,j⟩
  cases i <;> cases j <;> decide
theorem vertex (i : Ix) : i ∈ vertices := by cases i <;> decide
variable {K I J : Type} [Zero K] [Add K] (m : Scalars K)
def totalOn (f : I → K) : List I → K
  | [] => 0
  | x :: xs => f x + totalOn f xs
include m in
theorem Scalars.assoc (a b c : K) : (a+b)+c = a+(b+c) := by
  have h := m.shuffle a b 0 c
  rw [m.left, m.right] at h
  exact h
include m in
theorem Scalars.swap (a b c : K) : a+(b+c) = b+(a+c) := by
  have h := m.shuffle 0 a b c
  rw [m.left, m.left] at h
  exact h
theorem totalOn_eq (f g : I → K) (l : List I)
    (h : ∀ i, f i = g i) : totalOn f l = totalOn g l := by
  rw [funext h]
include m
theorem totalOn_zero (f : I → K) (l : List I) (h : ∀ i, i ∈ l → f i = 0) :
    totalOn f l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [totalOn, h i (List.Mem.head _), m.left]
    exact ih fun j hj => h j (List.Mem.tail _ hj)
theorem totalOn_one (f : I → K) (l : List I) (i : I)
    (nd : l.Nodup) (hi : i ∈ l) (h : ∀ j, j ≠ i → f j = 0) :
    totalOn f l = f i := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [totalOn, totalOn_zero m f l (by
        intro k hk
        exact h k (fun e => hn (e ▸ hk))), m.right]
    · rw [totalOn, h j (fun e => hn (e.symm ▸ hi)), m.left, ih hd hi]
theorem totalOn_add (f g : I → K) (l : List I) :
    totalOn (fun i => f i + g i) l = totalOn f l + totalOn g l := by
  induction l with
  | nil => exact (m.right 0).symm
  | cons i l ih => rw [totalOn, totalOn, totalOn, ih, m.shuffle]
theorem totalOn_append (f : I → K) (l k : List I) :
    totalOn f (l ++ k) = totalOn f l + totalOn f k := by
  induction l with
  | nil => exact (m.left _).symm
  | cons i l ih =>
    change f i + totalOn f (l ++ k) = (f i + totalOn f l) + totalOn f k
    rw [ih, m.assoc]
theorem totalOn_perm (f : I → K) {l k : List I} (h : l.Perm k) :
    totalOn f l = totalOn f k := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [totalOn, totalOn, ih]
  | swap i j l => exact m.swap (f j) (f i) (totalOn f l)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
omit m in
theorem totalOn_map (f : J → K) (g : I → J) (l : List I) :
    totalOn f (l.map g) = totalOn (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, totalOn, totalOn, ih]
theorem totalOn_flat (f : J → K) (g : I → List J) (l : List I) :
    totalOn f (l.flatMap g) = totalOn (fun i => totalOn f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change totalOn f (g i ++ l.flatMap g) = totalOn f (g i) +
      totalOn (fun j => totalOn f (g j)) l
    rw [totalOn_append m, ih]
theorem dot_as_sum (X : Pair → K) (f : Pair → Int) (l : List Pair) :
    dot m X f l = totalOn (fun p => m.scale (f p) (X p)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [dot, totalOn, ih]
theorem dot_full (X : Pair → K) (f : Pair → Int) :
    dot m X f square =
      totalOn (fun i => totalOn (fun j => m.scale (f (i,j)) (X (i,j))) vertices) vertices := by
  rw [dot_as_sum, square, totalOn_flat m]
  apply totalOn_eq
  intro i
  rw [totalOn_map]
theorem dot_symmetric (X : Pair → K) (f : Pair → Int)
    (diag : ∀ i, X (i,i) = 0) (sym : ∀ i j, X (i,j) = X (j,i)) :
    dot m X f square = dot m X (fun p => f p + f (flip p)) cells := by
  rw [dot_as_sum, totalOn_perm m _ rearrange, arranged,
      totalOn_append m, totalOn_append m, totalOn_map, totalOn_map]
  rw [totalOn_zero m _ vertices (by
    intro i _
    rw [diag, m.scale_zero]), m.right, ← totalOn_add m, dot_as_sum]
  apply totalOn_eq
  rintro ⟨i,j⟩
  change m.scale (f (i,j)) (X (i,j)) + m.scale (f (j,i)) (X (j,i)) =
    m.scale (f (i,j) + f (j,i)) (X (i,j))
  rw [sym j i, m.add_scale]
end SixBase
end
section
namespace SixBase
structure Domain (K : Type) [Zero K] [Add K] [Sub K] [Mul K]
    extends Scalars K where
  cast : Int → K
  scale_as_mul : ∀ z x, scale z x = cast z * x
  mul_zero : ∀ x : K, x * 0 = 0
  mul_comm : ∀ x y : K, x*y = y*x
  mul_assoc : ∀ x y z : K, x*y*z = x*(y*z)
  add_mul : ∀ x y z : K, (x+y)*z = x*z + y*z
  sub_mul : ∀ x y z : K, (x-y)*z = x*z - y*z
  cross : ∀ x y z : K, (x-y) + (y-z) = x-z
  diff_add : ∀ a b c d : K, (a+b)-(c+d) = (a-c)+(b-d)
  diff_left : ∀ a b c : K, (a+b)-(a+c) = b-c
  diff_right : ∀ a b c : K, (a+b)-(c+b) = a-c
  sub_ne : ∀ x y : K, x ≠ y → x-y ≠ 0
  add_cancel : ∀ x y z : K, x+z = y+z → x = y
  mul_cancel : ∀ x y z : K, z ≠ 0 → x*z = y*z → x = y
variable {K : Type} [Zero K] [Add K] [Sub K] [Mul K] (D : Domain K)
include D
theorem Domain.mul_sub (a b c : K) : a*(b-c) = a*b - a*c := by
  rw [D.mul_comm, D.sub_mul, D.mul_comm b, D.mul_comm c]
theorem Domain.deltaTwo (y x : K) : y*y - x*x = (y+x)*(y-x) := by
  rw [D.add_mul, D.mul_sub, D.mul_sub, D.mul_comm y x, D.cross]
theorem Domain.deltaStep (y x v u g : K) (h : v-u = g*(y-x)) :
    v*y - u*x = (g*y+u)*(y-x) := by
  calc
    _ = (v*y-u*y)+(u*y-u*x) := (D.cross ..).symm
    _ = (v-u)*y + u*(y-x) := by rw [D.sub_mul, D.mul_sub]
    _ = (g*y+u)*(y-x) := by
      rw [h, D.add_mul, D.mul_assoc, D.mul_comm (y-x) y, D.mul_assoc g]
def Quad (a b x : K) : Prop := x*x = a + b*x
def Cubic (a b c x : K) : Prop := x*x*x = (a+b*x)+c*(x*x)
theorem Domain.quad (a b x y : K) (hx : Quad a b x) (hy : Quad a b y)
    (h : y ≠ x) : y+x = b := by
  apply D.mul_cancel _ _ (y-x) (D.sub_ne y x h)
  rw [← D.deltaTwo, hx, hy, D.diff_left, D.mul_sub]
theorem Domain.cubic (a b c x y : K) (hx : Cubic a b c x) (hy : Cubic a b c y)
    (h : y ≠ x) : (y+x)*y + x*x = b + c*(y+x) := by
  apply D.mul_cancel _ _ (y-x) (D.sub_ne y x h)
  rw [← D.deltaStep y x (y*y) (x*x) (y+x) (D.deltaTwo y x), hx, hy,
      D.diff_add, D.diff_left, ← D.mul_sub, ← D.mul_sub, D.deltaTwo,
      D.add_mul b, D.mul_assoc c]
theorem Domain.cubicThree (a b c x y z : K) (hx : Cubic a b c x)
    (hy : Cubic a b c y) (hz : Cubic a b c z) (hyx : y ≠ x)
    (hzx : z ≠ x) (hzy : z ≠ y) : z+(y+x) = c := by
  apply D.mul_cancel _ _ (z-y) (D.sub_ne z y hzy)
  calc
    _ = (z+x)*z - (y+x)*y := by
      rw [D.add_mul, D.mul_comm z (z-y), D.sub_mul, D.mul_sub (y+x)]
      calc
        _ = (((z+x)-(y+x))*z)+((y+x)*z-(y+x)*y) := by
          rw [D.diff_right, D.sub_mul]
        _ = _ := by rw [D.sub_mul, D.cross]
    _ = ((z+x)*z + x*x) - ((y+x)*y + x*x) := (D.diff_right ..).symm
    _ = c*(z-y) := by
      rw [D.cubic a b c x z hx hz hzx, D.cubic a b c x y hx hy hyx,
          D.diff_left, ← D.mul_sub, D.diff_right]
theorem Domain.quadBound (a b : K) (l : List K)
    (nd : l.Nodup) (h : ∀ x, x ∈ l → Quad a b x) : l.length ≤ 2 := by
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_succ _
  | [_,_] => exact Nat.le_refl _
  | x :: y :: z :: _ =>
    simp only [List.nodup_cons] at nd
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hz := h z (by simp)
    have hyx : y ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzx : z ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzy : z ≠ y := fun e => nd.2.1 (by rw [← e]; simp)
    exact False.elim (hzy (D.add_cancel _ _ x
      ((D.quad _ _ _ _ hx hz hzx).trans (D.quad _ _ _ _ hx hy hyx).symm)))
theorem Domain.cubicBound (a b c : K) (l : List K)
    (nd : l.Nodup) (h : ∀ x, x ∈ l → Cubic a b c x) : l.length ≤ 3 := by
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_succ_of_le (Nat.le_succ _)
  | [_,_] => exact Nat.le_succ _
  | [_,_,_] => exact Nat.le_refl _
  | x :: y :: z :: w :: _ =>
    simp only [List.nodup_cons] at nd
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hz := h z (by simp)
    have hw := h w (by simp)
    have hyx : y ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzx : z ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hwx : w ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzy : z ≠ y := fun e => nd.2.1 (by rw [← e]; simp)
    have hwy : w ≠ y := fun e => nd.2.1 (by rw [← e]; simp)
    have hwz : w ≠ z := fun e => nd.2.2.1 (by rw [← e]; simp)
    exact False.elim (hwz (D.add_cancel _ _ (y+x)
      ((D.cubicThree _ _ _ _ _ _ hx hy hw hyx hwx hwy).trans
        (D.cubicThree _ _ _ _ _ _ hx hy hz hyx hzx hzy).symm)))
end SixBase
end
section
namespace SixBase
variable {K I J : Type} [Zero K] [Add K] (m : Scalars K)
def act (A : Mat) (x : Ix → K) (i : Ix) :=
  totalOn (fun j => m.scale (A i j) (x j)) vertices
include m
theorem totalOn_commute (f : I → J → K) (l : List I) (s : List J) :
    totalOn (fun i => totalOn (f i) s) l =
      totalOn (fun j => totalOn (fun i => f i j) l) s := by
  induction l with
  | nil =>
    symm
    exact totalOn_zero m _ _ (fun _ _ => rfl)
  | cons i l ih =>
    change totalOn (f i) s + totalOn (fun k => totalOn (f k) s) l =
      totalOn (fun j => f i j + totalOn (fun k => f k j) l) s
    rw [ih, totalOn_add m]
theorem totalOn_scale (z : Int) (f : I → K) (l : List I) :
    totalOn (fun i => m.scale z (f i)) l = m.scale z (totalOn f l) := by
  induction l with
  | nil => exact (m.scale_zero z).symm
  | cons i l ih => rw [totalOn, totalOn, m.scale_add, ih]
theorem prod_scale (A B : Mat) (i j : Ix) (t : K) :
    m.scale (prod A B i j) t =
      totalOn (fun k => m.scale (A i k) (m.scale (B k j) t)) vertices := by
  simp only [prod, vertices, totalOn, m.add_scale, m.scale_mul, m.assoc, m.right]
theorem act_prod (A B : Mat) (x : Ix → K) (i : Ix) :
    act m (prod A B) x i = act m A (act m B x) i := by
  let f := fun j k => m.scale (A i k) (m.scale (B k j) (x j))
  calc
    _ = totalOn (fun j => totalOn (f j) vertices) vertices :=
      totalOn_eq _ _ _ fun j => prod_scale m A B i j (x j)
    _ = totalOn (fun k => totalOn (fun j => f j k) vertices) vertices :=
      totalOn_commute m f vertices vertices
    _ = act m A (act m B x) i :=
      totalOn_eq _ _ _ fun k =>
        totalOn_scale m (A i k) (fun j => m.scale (B k j) (x j)) vertices
theorem act_linear {n : Nat} (P A S : Mat) (x : Ix → K) (i : Ix) (a b c : Int)
    (pad : ∀ j, n ≤ num j → x j = 0)
    (h : ∀ j, num j < n → P i j = (if i = j then a else 0) + b*A i j + c*S i j) :
    act m P x i = m.scale a (x i) + m.scale b (act m A x i) + m.scale c (act m S x i) := by
  let diag := fun j => m.scale (if i = j then a else 0) (x j)
  let u := fun j => m.scale b (m.scale (A i j) (x j))
  let v := fun j => m.scale c (m.scale (S i j) (x j))
  have dh : totalOn diag vertices = m.scale a (x i) := by
    rw [totalOn_one m diag vertices i (by decide) (vertex i) (by
      intro j hj
      simp only [diag, if_neg (Ne.symm hj), m.zero_scale])]
    simp only [diag, if_true]
  have uh : totalOn u vertices = m.scale b (act m A x i) :=
    totalOn_scale m b (fun j => m.scale (A i j) (x j)) vertices
  have vh : totalOn v vertices = m.scale c (act m S x i) :=
    totalOn_scale m c (fun j => m.scale (S i j) (x j)) vertices
  rw [← dh, ← uh, ← vh, ← totalOn_add m, ← totalOn_add m]
  apply totalOn_eq
  intro j
  by_cases h' : num j < n
  · rw [h j h', m.add_scale, m.add_scale, m.scale_mul, m.scale_mul]
  · simp only [diag, u, v, pad j (Nat.le_of_not_gt h'), m.scale_zero, m.right]
omit m
variable [Sub K] [Mul K] (D : Domain K)
include D in
theorem Domain.mul_add (a b c : K) : a*(b+c) = a*b+a*c := by
  rw [D.mul_comm, D.add_mul, D.mul_comm b, D.mul_comm c]
include D in
theorem totalOn_mul (z : K) (f : I → K) (l : List I) :
    totalOn (fun i => z * f i) l = z * totalOn f l := by
  induction l with
  | nil => exact (D.mul_zero z).symm
  | cons i l ih => rw [totalOn, totalOn, D.mul_add, ih]
theorem act_mul (A : Mat) (x : Ix → K) (z : K) (i : Ix) :
    act D.toScalars A (fun j => z * x j) i = z * act D.toScalars A x i := by
  unfold act
  rw [← totalOn_mul D]
  apply totalOn_eq
  intro j
  rw [D.scale_as_mul, D.scale_as_mul, ← D.mul_assoc, D.mul_comm (D.cast _), D.mul_assoc]
end SixBase
end
section
namespace SixBase
variable {K : Type} [Zero K] [Add K] [Sub K] [Mul K] (D : Domain K)
def Eigen (A : Mat) (n : Nat) (z : K) : Prop :=
  ∃ x : Ix → K, (∃ i, x i ≠ 0) ∧ (∀ i, n ≤ num i → x i = 0) ∧
    ∀ i, act D.toScalars A x i = z * x i
def Few (A : Mat) (n d : Nat) : Prop :=
  ∀ l : List K, l.Nodup → (∀ z, z ∈ l → Eigen D A n z) → l.length ≤ d
theorem power_two {A : Mat} {x : Ix → K} {z : K}
    (h : ∀ i, act D.toScalars A x i = z * x i) (i : Ix) :
    act D.toScalars (prod A A) x i = (z*z) * x i := by
  rw [act_prod, funext h, act_mul D, h i, D.mul_assoc]
theorem power_three {A : Mat} {x : Ix → K} {z : K}
    (h : ∀ i, act D.toScalars A x i = z * x i) (i : Ix) :
    act D.toScalars (prod A (prod A A)) x i = (z*z*z) * x i := by
  rw [act_prod, funext (power_two D h), act_mul D, h i, D.mul_assoc (z*z)]
theorem Cert.few {A : Mat} {n d : Nat} (cert : Cert A n d) : Few D A n d := by
  obtain ⟨S,a,b,c,deg,hs,hp,_⟩ := cert.checks
  have he : prod A A = S := funext fun i => funext (hs i)
  subst S
  intro l nd eig
  rcases deg with rfl | ⟨rfl,rfl⟩
  · apply D.cubicBound (D.cast a) (D.cast b) (D.cast c) l nd
    intro z hz
    obtain ⟨x,⟨i,hi⟩,pad,hx⟩ := eig z hz
    have ni : num i < n := Nat.lt_of_not_ge fun ge => hi (pad i ge)
    have h := act_linear D.toScalars (prod A (prod A A)) A (prod A A) x i a b c pad
      (fun j nj => hp i j ni nj)
    rw [power_three D hx, hx i, power_two D hx] at h
    simp only [D.scale_as_mul, ← D.mul_assoc, ← D.add_mul] at h
    rw [D.mul_assoc (D.cast c) z z] at h
    exact D.mul_cancel _ _ _ hi h
  · apply D.quadBound (D.cast a) (D.cast b) l nd
    intro z hz
    obtain ⟨x,⟨i,hi⟩,pad,hx⟩ := eig z hz
    have ni : num i < n := Nat.lt_of_not_ge fun ge => hi (pad i ge)
    have h := act_linear D.toScalars (prod A A) A (prod A A) x i a b 0 pad
      (fun j nj => hp i j ni nj)
    rw [power_two D hx, hx i, D.zero_scale, D.right] at h
    simp only [D.scale_as_mul, ← D.mul_assoc, ← D.add_mul] at h
    exact D.mul_cancel _ _ _ hi h
end SixBase
end
section
namespace SixBase
variable {K : Type} [Zero K] [Add K] (m : Scalars K)
def leftProduct (A : Mat) (X : Pair → K) (i j : Ix) : K :=
  totalOn (fun u => m.scale (A i u) (X (u,j))) vertices
def rightProduct (X : Pair → K) (A : Mat) (i j : Ix) : K :=
  totalOn (fun u => m.scale (A u j) (X (i,u))) vertices
def traceRight (X : Pair → K) (S : Mat) : K :=
  totalOn (fun i => rightProduct m X S i i) vertices
def leftCoeff (A : Mat) (i j : Ix) (p : Pair) : Int :=
  if j = p.2 then A i p.1 else 0
def rightCoeff (A : Mat) (i j : Ix) (p : Pair) : Int :=
  if i = p.1 then A p.2 j else 0
theorem evalLeft (X : Pair → K) (A : Mat) (i j : Ix) :
    dot m X (leftCoeff A i j) square = leftProduct m A X i j := by
  rw [dot_full, leftProduct]
  apply totalOn_eq
  intro u
  rw [totalOn_one m _ vertices j (by decide) (vertex j) (by
    intro v hv
    simp only [leftCoeff, if_neg (Ne.symm hv), m.zero_scale])]
  simp only [leftCoeff, if_true]
theorem evalRight (X : Pair → K) (A : Mat) (i j : Ix) :
    dot m X (rightCoeff A i j) square = rightProduct m X A i j := by
  rw [dot_full, rightProduct]
  rw [totalOn_one m _ vertices i (by decide) (vertex i) (by
    intro u hu
    apply totalOn_zero m
    intro v _
    simp only [rightCoeff, if_neg (Ne.symm hu), m.zero_scale])]
  simp only [rightCoeff, if_true]
theorem evalComm {X : Pair → K} (diag : ∀ i, X (i,i) = 0)
    (sym : ∀ i j, X (i,j) = X (j,i)) (A S : Mat) (i j : Ix)
    (eq : leftProduct m A X i j = rightProduct m X A i j) :
    dot m X (fun p => coeff A S p.1 p.2 (.comm i j)) cells = 0 := by
  let f : Pair → Int := fun q => -1 * rightCoeff A i j q + leftCoeff A i j q
  have h : (fun p : Pair => coeff A S p.1 p.2 (.comm i j)) =
      (fun p => f p + f (flip p)) := by
    funext p
    rcases p with ⟨u,v⟩
    simp only [coeff, f, leftCoeff, rightCoeff, flip]
    omega
  rw [h, ← dot_symmetric m X f diag sym]
  unfold f
  rw [dot_linear, evalRight, evalLeft, eq]
  let x := rightProduct m X A i j
  calc
    m.scale (-1) x + x = m.scale (-1) x + m.scale 1 x := by rw [m.one_scale]
    _ = 0 := by rw [← m.add_scale, show (-1 : Int) + 1 = 0 by decide, m.zero_scale]
theorem evalTrace {X : Pair → K} (diag : ∀ i, X (i,i) = 0)
    (sym : ∀ i j, X (i,j) = X (j,i)) (A S : Mat)
    (eq : traceRight m X S = 0) :
    dot m X (fun p => coeff A S p.1 p.2 .traceTwo) cells = 0 := by
  let f : Pair → Int := fun p => S p.2 p.1
  have h : (fun p : Pair => coeff A S p.1 p.2 .traceTwo) =
      (fun p => f p + f (flip p)) := by
    funext p
    exact Int.add_comm _ _
  rw [h, ← dot_symmetric m X f diag sym, dot_full]
  exact eq
def SmallSMP (A : Mat) (n : Nat) : Prop :=
  ∀ X : Pair → K, (∀ i j, X (i,j) = X (j,i)) → (∀ i, X (i,i) = 0) →
    (∀ i j, n ≤ num j → X (i,j) = 0) →
    (∀ i j, A i j ≠ 0 → X (i,j) = 0) →
    (∀ i j, leftProduct m A X i j = rightProduct m X A i j) →
    traceRight m X (prod A A) = 0 → ∀ p, X p = 0
theorem num_injective (i j : Ix) : num i = num j → i = j := by
  cases i <;> cases j <;> decide
theorem Cert.smp {A : Mat} {n d : Nat} (cert : Cert A n d) : SmallSMP m A n := by
  obtain ⟨S,_,_,_,_,hs,_,hi⟩ := cert.checks
  have he : prod A A = S := funext fun i => funext (hs i)
  subst S
  intro X sym diag pad supp comm tr
  have ev : EvaluatesToZero m X A (prod A A) := by
    intro t
    cases t with
    | comm i j => exact evalComm m diag sym A _ i j (comm i j)
    | traceTwo => exact evalTrace m diag sym A _ tr
  have zero := hi.zeroUpper m X (by
    rintro ⟨i,j⟩ hp hx
    refine ⟨(cells_iff i j).mp hp, ?_, ?_⟩
    · exact Nat.lt_of_not_ge fun ge => hx (pad i j ge)
    · exact Classical.byContradiction fun nz => hx (supp i j nz)) ev
  rintro ⟨i,j⟩
  rcases Nat.lt_trichotomy (num i) (num j) with h | h | h
  · exact zero _ ((cells_iff i j).mpr h)
  · rw [num_injective _ _ h, diag]
  · rw [sym i j]
    exact zero _ ((cells_iff j i).mpr h)
end SixBase
end
section
namespace SixBase
variable {V K : Type} [Zero K] [Add K] [Sub K] [Mul K] (D : Domain K)
variable {R : V → V → Prop} {s t : Nat}
structure Embedded (R : V → V → Prop) (A : Mat) (n d : Nat) (f : Ix → V) : Prop where
  range : 1 ≤ n ∧ n ≤ 6
  symmetric : ∀ i j, A i j = A j i
  padded : ∀ i j, n ≤ num j → A i j = 0
  smp : SmallSMP D.toScalars A n
  few : Few D A n d
  injective : ∀ i j, f i = f j → i = j
  subgraph : ∀ i j, Edge A i j → R (f i) (f j)
def Saving (R : V → V → Prop) (s : Nat) : Prop :=
  s = 0 ∨ ∃ A n d f, Embedded D R A n d f ∧ s + d ≤ n
theorem Cert.embedded {A : Mat} {n d : Nat} (h : Cert A n d)
    {f : Ix → V} (hi : ∀ i j, f i = f j → i = j)
    (he : ∀ i j, Edge A i j → R (f i) (f j)) :
    Embedded D R A n d f :=
  ⟨h.range, h.symmetric, h.padded, h.smp D.toScalars, h.few D, hi, he⟩
theorem Witness.saving (w : Witness R s) : Saving D R s := by
  rcases w with h | ⟨A,n,d,f,c,hi,he,hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨A,n,d,f,c.embedded D hi he,hn⟩
theorem spectralPair {R : Fin 6 → Fin 6 → Prop} (sy : Symm R) :
    ∃ s t, Saving D R s ∧ Saving D (Complement R) t ∧ 6 ≤ s + t + 2 := by
  obtain ⟨s,t,hs,ht,total⟩ := certificates sy
  exact ⟨s,t,hs.saving D,ht.saving D,total⟩
def SubgraphLaw (R : V → V → Prop) (s : Nat) : Prop :=
  ∀ {A n d f}, Embedded D R A n d f → n ≤ s + d
theorem transfer (h : SubgraphLaw D R s) : Transfer R s :=
  fun {_ _ _} cert _ hi he => h (cert.embedded D hi he)
theorem six_spectral {R : Fin 6 → Fin 6 → Prop} (sy : Symm R)
    (sr : SubgraphLaw D R s) (sb : SubgraphLaw D (Complement R) t) :
    6 ≤ s + t + 2 := finSix sy (transfer D sr) (transfer D sb)
end SixBase
end
section
namespace Combined
variable {n : Nat}
private theorem skipIndex {k : Nat} (v : Fin k) :
    ∃ f : Fin (k-1) → Fin k, Function.Injective f ∧ ∀ i, f i ≠ v := by
  let f : Fin (k-1) → Fin k := fun i =>
    ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have e := congrArg Fin.val h
    dsimp only [f] at e
    split at e <;> split at e <;> exact Fin.ext (by omega)
  · intro i h
    have e := congrArg Fin.val h
    dsimp only [f] at e
    split at e <;> omega
private theorem omitList (l : List (Fin n)) :
    ∃ f : Fin (n-l.length) → Fin n, Function.Injective f ∧ ∀ i, f i ∉ l := by
  induction l with
  | nil => exact ⟨fun i => i, fun _ _ e => e, fun _ => List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨f,hf,avoid⟩ := ih
    rw [List.length_cons, ← Nat.sub_sub]
    by_cases h : ∃ i, f i = x
    · obtain ⟨j,hj⟩ := h
      obtain ⟨p,hp,hj'⟩ := skipIndex j
      refine ⟨fun i => f (p i), fun _ _ e => hp (hf e), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact hj' i (hf (e.trans hj.symm))
      · exact avoid _ e
    · let p : Fin (n-l.length-1) → Fin (n-l.length) := fun i => ⟨i.val,by omega⟩
      have hp : Function.Injective p := by
        intro i j e
        have := congrArg Fin.val e
        exact Fin.ext this
      refine ⟨fun i => f (p i), fun _ _ e => hp (hf e), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact h ⟨_,e⟩
      · exact avoid _ e
private theorem twoOutside (hn : 6 ≤ n) (a b c d : Fin n) :
    ∃ i j, i ≠ j ∧
      (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) ∧
      (j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d) := by
  obtain ⟨p,hp,avoid⟩ := omitList [a,b,c,d]
  have out (i) : p i ≠ a ∧ p i ≠ b ∧ p i ≠ c ∧ p i ≠ d := by
    have h := avoid i
    simp only [List.mem_cons] at h
    exact ⟨fun he => h (.inl he), fun he => h (.inr (.inl he)),
      fun he => h (.inr (.inr (.inl he))), fun he => h (.inr (.inr (.inr (.inl he))))⟩
  let i : Fin (n-[a,b,c,d].length) := ⟨0,by simp only [List.length_cons,List.length_nil]; omega⟩
  let j : Fin (n-[a,b,c,d].length) := ⟨1,by simp only [List.length_cons,List.length_nil]; omega⟩
  refine ⟨p i,p j,?_,out i,out j⟩
  intro h
  exact (by decide : (0:Nat) ≠ 1) (congrArg Fin.val (hp h))
variable {G : Fin n → Fin n → Prop}
private theorem noTriangle (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (forest : ¬ LinearForest.VertexCycle G) (a b c : Fin n)
    (ab : G a b) (ac : G a c) (bc : G b c) : False := by
  have ne (i j : Fin n) (h : G i j) : i ≠ j := fun e => lo i (e.symm ▸ h)
  let S := fun v => v = a ∨ v = b ∨ v = c
  have ha : S a := .inl rfl
  have hb : S b := .inr (.inl rfl)
  have hc : S c := .inr (.inr rfl)
  obtain ⟨v,hv,leaf⟩ := LinearForest.leafIn sy lo forest S ⟨a,ha⟩
  rcases hv with rfl | rfl | rfl
  · exact ne _ _ bc (leaf _ _ hb hc ab ac)
  · exact ne _ _ ac (leaf _ _ ha hc (sy _ _ ab) bc)
  · exact ne _ _ ab (leaf _ _ ha hb (sy _ _ ac) (sy _ _ bc))
private theorem oneCommon (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (forest : ¬ LinearForest.VertexCycle G) (a b c d : Fin n)
    (ab : a ≠ b) (cd : c ≠ d) (ac : G a c) (ad : G a d)
    (bc : G b c) (bd : G b d) : False := by
  let S := fun v => v = a ∨ v = b ∨ v = c ∨ v = d
  have ha : S a := .inl rfl
  have hb : S b := .inr (.inl rfl)
  have hc : S c := .inr (.inr (.inl rfl))
  have hd : S d := .inr (.inr (.inr rfl))
  obtain ⟨v,hv,leaf⟩ := LinearForest.leafIn sy lo forest S ⟨a,ha⟩
  rcases hv with rfl | rfl | rfl | rfl
  · exact cd (leaf _ _ hc hd ac ad)
  · exact cd (leaf _ _ hc hd bc bd)
  · exact ab (leaf _ _ ha hb (sy _ _ ac) (sy _ _ bc))
  · exact ab (leaf _ _ ha hb (sy _ _ ad) (sy _ _ bd))
private def BlueBound (G : Fin n → Fin n → Prop) : Prop :=
  ∀ (v : Fin n) (a : Nat) (g : Fin a → Fin n),
    (∀ i j, g i = g j → i = j) →
    (∀ i, (v ≠ g i ∧ ¬ G v (g i)) ∧
      ∃ w, (v ≠ w ∧ ¬ G v w) ∧ (g i ≠ w ∧ ¬ G (g i) w)) → a ≤ n-3
private theorem hub (hn : 6 ≤ n) (blue : BlueBound G)
    (v x : Fin n) (only : ∀ w, G v w → w = x) :
    ∃ y, y ≠ v ∧ y ≠ x ∧ ∀ w, w ≠ v → w ≠ x → w ≠ y → G y w := by
  obtain ⟨f,hf,hout⟩ := omitList [v,x]
  have out (i) : f i ≠ v ∧ f i ≠ x := by
    have h := hout i
    simp only [List.mem_cons] at h
    exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e))⟩
  apply Classical.byContradiction
  intro bad
  have many : n-[v,x].length ≤ n-3 := by
    apply blue v _ f (fun _ _ e => hf e)
    intro i
    refine ⟨⟨(out i).1.symm,fun e => (out i).2 (only _ e)⟩, ?_⟩
    apply Classical.byContradiction
    intro none
    refine bad ⟨f i,(out i).1,(out i).2,?_⟩
    intro w wv wx wy
    apply Classical.byContradiction
    intro e
    exact none ⟨w,⟨wv.symm,fun ew => wx (only _ ew)⟩,wy.symm,e⟩
  simp only [List.length_cons,List.length_nil] at many
  omega
theorem noHubSix {n : Nat} (G : Fin n → Fin n → Prop)
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i) (hn : 6 ≤ n)
    (forest : ¬ LinearForest.VertexCycle G)
    (blue : ∀ (v : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, (v ≠ g i ∧ ¬ G v (g i)) ∧
        ∃ w, (v ≠ w ∧ ¬ G v w) ∧ (g i ≠ w ∧ ¬ G (g i) w)) → a ≤ n-3) :
    False := by
  obtain ⟨v,_,leaf⟩ := LinearForest.leafIn sy lo forest (fun _ => True)
    ⟨⟨0,by omega⟩,True.intro⟩
  have hx : ∃ x, ∀ w, G v w → w = x := by
    by_cases h : ∃ w, G v w
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun w e => leaf w x True.intro True.intro e hx⟩
    · exact ⟨v,fun w e => False.elim (h ⟨w,e⟩)⟩
  obtain ⟨x, unique⟩ := hx
  obtain ⟨y,yv,yx,hy⟩ := hub hn blue v x unique
  have hz : ∃ z, z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ G x z := by
    obtain ⟨a,b,ab,⟨av,ax,ay,_⟩,⟨bv,bx,by',_⟩⟩ := twoOutside hn v x y v
    by_cases h : G x a
    · exact ⟨b,bv,bx,by',fun hb => oneCommon sy lo forest y x a b yx ab
        (hy _ av ax ay) (hy _ bv bx by') h hb⟩
    · exact ⟨a,av,ax,ay,h⟩
  obtain ⟨z,zv,zx,zy,xz⟩ := hz
  have zu (w) (e : G z w) : w = y := by
    have wv : w ≠ v := by
      intro he
      subst w
      exact zx (unique z (sy _ _ e))
    have wx : w ≠ x := by
      intro he
      subst w
      exact xz (sy _ _ e)
    apply Classical.byContradiction
    intro wy
    exact noTriangle sy lo forest y z w (hy _ zv zx zy) (hy _ wv wx wy) e
  obtain ⟨t,_,ty,ht⟩ := hub hn blue z y zu
  have outside (w : Fin n) (wv : w ≠ v) (wx : w ≠ x) : w ≠ t := by
    intro e
    subst w
    exact wx (unique _ (sy _ _ (ht v zv.symm yv.symm wv.symm)))
  obtain ⟨a,b,ab,⟨av,ax,ay,az⟩,⟨bv,bx,by',bz⟩⟩ := twoOutside hn v x y z
  exact oneCommon sy lo forest y t a b ty.symm ab
    (hy _ av ax ay) (hy _ bv bx by') (ht _ az ay (outside _ av ax)) (ht _ bz by' (outside _ bv bx))
theorem noHub {n : Nat} (G : Fin n → Fin n → Prop)
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i) (hn : 7 ≤ n)
    (forest : ¬ LinearForest.VertexCycle G)
    (blue : ∀ (v : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, (v ≠ g i ∧ ¬ G v (g i)) ∧
        ∃ w, (v ≠ w ∧ ¬ G v w) ∧ (g i ≠ w ∧ ¬ G (g i) w)) → a ≤ n-3) :
    False :=
  noHubSix G sy lo (by omega) forest blue
end Combined
end
section
namespace Combined
open Augment NG.Release LongPathDegree
open SixBase (Complement)
private theorem omitIndex {k : Nat} (hk : 1 ≤ k) (x : Fin k) :
    ∃ f : Fin (k-1) → Fin k, (∀ i j, f i = f j → i = j) ∧ ∀ i, f i ≠ x := by
  let f : Fin (k-1) → Fin k := fun i =>
    ⟨if i.val < x.val then i.val else i.val + 1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> split at a <;> omega
  · intro i h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> omega
private theorem obstruction {n k s t : Nat}
    (R B : Fin n → Fin n → Prop)
    (swap : ∀ i j, i ≠ j → ¬ B i j → R i j)
    (sym : ∀ i j, R i j → R j i)
    (v : Fin n) (f : Fin k → Fin n)
    (hf : ∀ i j, f i = f j → i = j) (hB : ∀ i, B v (f i))
    (hs : 1 ≤ s) (ht : s ≤ t) (hk : t+2 ≤ k)
    (blue : ∀ (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, B v (g i) ∧ ∃ w, B v w ∧ B (g i) w) → a ≤ t)
    (red : ∀ (u : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, R u (g i) ∧ ∃ w, R u w ∧ R (g i) w) → a ≤ s) : False := by
  classical
  have gap : ∀ (a : Nat) (g : Fin a → Fin k), t < a →
      (∀ i j, g i = g j → i = j) →
      ∃ i, ∀ j, g i ≠ j → R (f (g i)) (f j) := by
    intro a g ha hgi
    apply Classical.byContradiction
    intro bad
    apply (Nat.not_le_of_lt ha)
    refine blue a (fun i => f (g i)) (fun i j h => hgi i j (hf _ _ h)) ?_
    intro i
    refine ⟨hB _, ?_⟩
    apply Classical.byContradiction
    intro hn
    apply bad
    refine ⟨i, ?_⟩
    intro j hij
    exact swap _ _ (fun he => hij (hf _ _ he)) (fun hb => hn ⟨f j, hB j, hb⟩)
  obtain ⟨y, hy⟩ := gap k (fun i => i) (by omega) (fun _ _ h => h)
  obtain ⟨p, hp, hpy⟩ := omitIndex (by omega) y
  obtain ⟨z, hz⟩ := gap (k-1) p (by omega) hp
  have ry : ∀ i, R (f y) (f (p i)) := fun i => hy _ (hpy i).symm
  have rz : ∀ i, i ≠ z → R (f (p z)) (f (p i)) :=
    fun i h => hz _ (fun he => h (hp _ _ he.symm))
  obtain ⟨q, _, hqz⟩ := omitIndex (by omega) z
  apply Nat.not_le_of_lt (show s < k-1 by omega)
  refine red (f y) (k-1) (fun i => f (p i))
    (fun i j h => hp _ _ (hf _ _ h)) ?_
  intro i
  refine ⟨ry i, ?_⟩
  by_cases hi : i = z
  · subst i
    let j : Fin (k-1-1) := ⟨0, by omega⟩
    exact ⟨f (p (q j)), ry _, rz _ (hqz _)⟩
  · exact ⟨f (p z), ry z, sym _ _ (rz i hi)⟩
variable {K : Type} [Zero K] [One K] [Add K] [Mul K] [Neg K] [Scalar K]
private theorem complement_sym {n : Nat} (G : GraphRel n) (sy : LongPathDegree.GraphSym G) :
    LongPathDegree.GraphSym (Complement G) :=
  fun x y e => ⟨Ne.symm e.1, fun h => e.2 (sy y x h)⟩
private theorem complement_inv {n : Nat} (G : GraphRel n) (lo : NoLoops G) :
    Complement (Complement G) = G := by
  funext i j
  apply propext
  constructor
  · intro h
    exact Classical.byContradiction fun no => h.2 ⟨h.1,no⟩
  · intro h
    refine ⟨?_,fun bad => bad.2 h⟩
    intro e
    subst j
    exact lo i h
private theorem complement_delete {m : Nat} (G : GraphRel (m+1)) (v : Fin (m+1)) :
    Complement (erasedGraph G v) = erasedGraph (Complement G) v := by
  funext i j
  apply propext
  constructor
  · exact fun h => ⟨fun e => h.1 (skipV_inj v i j e),h.2⟩
  · exact fun h => ⟨fun e => h.1 (congrArg (skipV v) e),h.2⟩
private theorem forest_zero {n : Nat} {G : GraphRel n} (h : CycleScores G 0) :
    ¬ LinearForest.VertexCycle G := by
  rintro ⟨k,hk,f,hi,edge⟩
  have c : VertexCycle G f :=
    ⟨hk,⟨fun _ _ e => hi e,fun i j e => edge i j (Or.inl e.symm)⟩,
      fun i j a b => edge i j (Or.inr ⟨a,b⟩)⟩
  have := h.1 k f c
  omega
def CycleInput (K : Type) [Zero K] [One K] [Add K] [Mul K] :=
  ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G → CycleScores G (saving K G)
private theorem ordered (bg : Background K) (cycles : CycleInput K)
    (m : Nat) (hm : 6 ≤ m)
    (ih : ∀ F : GraphRel m, LongPathDegree.GraphSym F → NoLoops F →
      m ≤ saving K F + saving K (Complement F) + 2)
    (G : GraphRel (m+1)) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (le : saving K G ≤ saving K (Complement G)) :
    m+1 ≤ saving K G + saving K (Complement G) + 2 := by
  let B := Complement G
  have bs := complement_sym G sy
  have bl : NoLoops B := fun i h => h.1 rfl
  have es (x : Fin (m+1)) : LongPathDegree.GraphSym (erasedGraph G x) :=
    fun i j => sy (skipV x i) (skipV x j)
  have el (x : Fin (m+1)) : NoLoops (erasedGraph G x) := fun i => lo (skipV x i)
  have red (x : Fin (m+1)) := H3 bg m G x sy lo (by omega)
  have blue (x : Fin (m+1)) := H3 bg m B x bs bl (by omega)
  apply Classical.byContradiction
  intro bad
  have del (x : Fin (m+1)) :
      saving K (erasedGraph G x) = saving K G ∧
      saving K (erasedGraph B x) = saving K B := by
    have h := ih (erasedGraph G x) (es x) (el x)
    rw [complement_delete] at h
    have h1 := (red x).1
    have h2 := (blue x).1
    dsimp only [B] at *
    omega
  have scores := cycles _ (by omega) G sy lo
  by_cases hz : saving K G = 0
  · rw [hz] at scores
    apply noHub G sy lo (by omega) (forest_zero scores)
    intro x a g inj hit
    have h : a ≤ saving K (Complement G) := (blue x).2 (del x).2 a g inj hit
    omega
  let d := fun x => saving K (erasedGraph G x)
  have deleted : DeletedCycles G d :=
    deletionTransport d skipV skipV_covers (fun x => (cycles m hm _ (es x) (el x)).1)
  obtain ⟨v, f, hf, hv⟩ :=
    h4FromCyclesAndLift (B := B) lo sy (fun _ _ ne h => ⟨ne,h⟩)
      scores d red deleted (by omega) (by omega) (by omega)
  exact obstruction (s := saving K G) (t := saving K (Complement G)) G B
    (fun i j ne h => Classical.byContradiction fun no => h ⟨ne,no⟩)
    sy v f hf hv (by omega) le (by omega)
    ((blue v).2 (del v).2) (fun x => (red x).2 (del x).1)
theorem total (bg : Background K) (cycles : CycleInput K)
    (base : ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G →
      6 ≤ saving K G + saving K (Complement G) + 2) :
    ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
      n ≤ saving K G + saving K (Complement G) + 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hn G sy lo
    by_cases small : m = 5
    · subst m
      exact base G sy lo
    have hm : 6 ≤ m := by omega
    rcases Nat.le_total (saving K G) (saving K (Complement G)) with le|ge
    · exact ordered bg cycles m hm (ih hm) G sy lo le
    · have eq := complement_inv G lo
      have t := ordered bg cycles m hm (ih hm) (Complement G)
        (complement_sym G sy) (fun i h => h.1 rfl) (by rw [eq]; exact ge)
      rw [eq] at t
      omega
private theorem lower {n : Nat} (bg : Background K) (hn : 1 ≤ n)
    (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (q : Nat)
    (hq : ∀ X : Mat (Fin n) K, exactGraph G X → q ≤ rootNumber (List.finRange n) X) :
    q + saving K G ≤ n := by
  let l := List.finRange n
  let u := finEnumeration n hn
  have pos := positive_of_cover l (bg.spectral _ u.nd u.full)
  exact comparison l n u pos G _ (counts_rootNumber l u.nd u.full pos) q _
    hq (goodMin bg l u.nd u.full G sy)
theorem complement_bound [Sub K] (bg : Background K) (cycles : CycleInput K)
    (D : SixBase.Domain K)
    (transfer : ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G →
      SixBase.SubgraphLaw D G (saving K G))
    (n : Nat) (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (a b : Nat)
    (qa : ∀ X : Mat (Fin n) K, exactGraph G X → a ≤ rootNumber (List.finRange n) X)
    (qb : ∀ X : Mat (Fin n) K, exactGraph (Complement G) X → b ≤ rootNumber (List.finRange n) X) :
    a + b ≤ n+2 := by
  have base (F : GraphRel 6) (fs : LongPathDegree.GraphSym F) (fl : NoLoops F) :
      6 ≤ saving K F + saving K (Complement F) + 2 :=
    SixBase.six_spectral D (fun {i j} => fs i j) (transfer F fs fl)
      (transfer _ (complement_sym F fs) (fun i h => h.1 rfl))
  have h := total bg cycles base n hn G sy lo
  have left := lower bg (by omega) G sy a qa
  have right := lower bg (by omega) (Complement G) (complement_sym G sy) b qb
  omega
end Combined
end
section
namespace NG.Release
open Augment Augment.Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
private def trimRoot (l : List I) (A Y : Mat I K) (a : K) : Mat I K :=
  addM (mm l Y A) (fun i j => -a * Y i j)
private theorem trim_trace (l : List I) (A Y B : Mat I K) (a : K) :
    trm l (trimRoot l A Y a) B = trm l Y (mm l A B) + -a * trm l Y B := by
  rw [trimRoot, trm_add, trm_cycle]
  apply congrArg (fun t => trm l Y (mm l A B) + t)
  unfold trm
  rw [← total_mul]
  apply total_eq
  intro i _
  unfold mm
  rw [← total_mul]
  apply total_eq
  intro j _
  exact mas _ _ _
private theorem trim_mv (l : List I) (A Y : Mat I K) (a r : K)
    (x : I → K) (hx : Eigen l A r x) (i : I) :
    mv l (trimRoot l A Y a) i x = (r + -a) * mv l Y i x := by
  let C : Mat I K := fun j _ => x j
  have h := congrArg (fun P : Mat I K => P i i) (mm_assoc l Y A C)
  have h' : mv l (mm l Y A) i x = r * mv l Y i x := by
    change mm l (mm l Y A) C i i = _
    change mm l (mm l Y A) C i i = mm l Y (mm l A C) i i at h
    rw [h]
    change total l (fun j => Y i j * mv l A j x) = r * total l (fun j => Y i j * x j)
    rw [← total_mul]
    apply total_eq
    intro j _
    rw [hx j, mul_swap]
  rw [mac, ← h']
  unfold mv trimRoot addM
  rw [← total_mul, ← total_add]
  apply total_eq
  intro j _
  rw [mac, mas (-a)]
variable [DecidableEq I]
private theorem power_filter (l : List I) (A : Mat I K) (cover : SpectralCover l A)
    (ev : Nat → K) (d : Nat) (Y : Mat I K)
    (kill : ∀ (r : K) (x : I → K), Eigen l A r x → (∃ j, x j ≠ 0) →
      (∀ p, p < d → ev p ≠ r) → ∀ i, mv l Y i x = 0)
    (low : ∀ k, k < d → trm l Y (mpow l A k) = 0) :
    ∀ k, trm l Y (mpow l A k) = 0 := by
  induction d generalizing Y with
  | zero =>
    have yz (i j) : Y i j = 0 := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨r,x,hx,h⟩ := cover (Y i) ⟨j,bad⟩
      have nx : ∃ j, x j ≠ 0 := by
        apply Classical.byContradiction
        intro ne
        apply h
        apply total_zero
        intro u _
        have z : x u = 0 := Classical.byContradiction fun hn => ne ⟨u,hn⟩
        rw [z,mlz]
      apply h
      refine Eq.trans ?_ (kill r x hx nx (fun _ p => False.elim (by omega)) i)
      apply total_eq
      intro u _
      exact mcm _ _
    intro k
    apply total_zero
    intro i _
    apply total_zero
    intro j _
    rw [yz,mlz]
  | succ d ih =>
    have step : ∀ k, trm l (trimRoot l A Y (ev d)) (mpow l A k) = 0 := by
      apply ih
      · intro r x hx nx outside i
        rw [trim_mv l A Y (ev d) r x hx]
        by_cases same : ev d = r
        · rw [same,ari,mlz]
        · have out : ∀ p, p < d+1 → ev p ≠ r := by
            intro p hp
            by_cases e : p = d
            · exact e ▸ same
            · exact outside p (by omega)
          rw [kill r x hx nx out i,mrz]
      · intro k hk
        rw [trim_trace]
        change trm l Y (mpow l A (k+1)) + -ev d * trm l Y (mpow l A k) = 0
        rw [low (k+1) (by omega),low k (by omega),mrz,arz]
    intro k
    induction k with
    | zero => exact low 0 (by omega)
    | succ k h =>
      have h' := step k
      rw [trim_trace,h,mrz,arz] at h'
      exact h'
theorem power_trace_iff (l : List I) (A Y : Mat I K) (cover : SpectralCover l A)
    (d : Nat) (hd : Counts l A d) :
    (∀ k, k < d → trm l Y (mpow l A k) = 0) ↔ ∀ k, trm l Y (mpow l A k) = 0 := by
  obtain ⟨ev,_,roots⟩ := hd
  refine ⟨power_filter l A cover ev d Y ?_,fun h k _ => h k⟩
  intro r x hx nx missing i
  obtain ⟨p,hp,e⟩ := (roots r).mp ⟨x,hx,nx⟩
  exact False.elim (missing p hp e)
theorem all_trace_iff (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (spec : ∀ A : Mat I K, GraphSym A → SpectralCover l A)
    (A Y : Mat I K) (ha : GraphSym A) :
    TraceTest l A Y ↔ ∀ k, trm l Y (mpow l A k) = 0 := by
  have pos := positive_of_cover l spec
  have le := rootNumber_le l nd full pos A ha
  have count := counts_rootNumber l nd full pos A ha
  refine ⟨fun test => (power_trace_iff l A Y (spec A ha) _ count).mp ?_,fun h k _ => h k⟩
  exact fun k hk => test k (Nat.lt_of_lt_of_le hk le)
def ValidAll (l : List I) (G : I → I → Prop) (A : Mat I K) : Prop :=
  exactGraph G A ∧
    ∀ Y : Mat I K, GraphSym Y → (∀ i, Y i i = 0) →
      (∀ i j, A i j ≠ 0 → Y i j = 0) → mm l A Y = mm l Y A →
      (∀ k, trm l Y (mpow l A k) = 0) → Y = fun _ _ => 0
theorem valid_iff_all (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (spec : ∀ A : Mat I K, GraphSym A → SpectralCover l A)
    (G : I → I → Prop) (A : Mat I K) :
    Valid l G A ↔ ValidAll l G A := by
  constructor
  · rintro ⟨ha,smp⟩
    refine ⟨ha,?_⟩
    intro Y sy diag edge comm test
    have pat : Pat G Y := by
      refine ⟨diag,?_⟩
      intro i j h
      by_cases eq : i = j
      · subst j
        exact diag i
      · exact edge i j ((ha.2 i j eq).mpr h)
    exact funext fun i => funext fun j =>
      smp Y sy pat (fun i j => congrFun (congrFun comm i) j) (fun k _ => test k) i j
  · rintro ⟨ha,smp⟩
    refine ⟨ha,?_⟩
    intro Y sy pat comm test i j
    have edge : ∀ u v, A u v ≠ 0 → Y u v = 0 := by
      intro u v h
      by_cases eq : u = v
      · subst v
        exact pat.1 u
      · exact pat.2 u v ((ha.2 u v eq).mp h)
    have hx := smp Y sy pat.1 edge (funext fun u => funext (comm u))
      ((all_trace_iff l nd full spec A Y ha.1).mp test)
    exact congrFun (congrFun hx i) j
end NG.Release
end
section
namespace NG.Release
open Augment
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
noncomputable def leastCost (p : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, p n then
    Classical.choose (attainedNat p h.choose h.choose_spec)
  else 0
theorem leastCost_of_min (p : Nat → Prop) (n : Nat)
    (witness : p n) (least : ∀ b, p b → n ≤ b) : leastCost p = n := by
  have h : ∃ a, p a := ⟨n,witness⟩
  unfold leastCost
  rw [dif_pos h]
  have D := Classical.choose_spec (attainedNat p h.choose h.choose_spec)
  exact Nat.le_antisymm (D.2 n witness) (least _ D.1)
def allCost (K : Type) [Zero K] [One K] [Add K] [Mul K]
    {n : Nat} (G : Fin n → Fin n → Prop) (d : Nat) : Prop :=
  ∃ A : Mat (Fin n) K, ValidAll (List.finRange n) G A ∧ Counts (List.finRange n) A d
noncomputable def allSaving (K : Type) [Zero K] [One K] [Add K] [Mul K]
    {n : Nat} (G : Fin n → Fin n → Prop) : Nat := n - leastCost (allCost K G)
variable {n : Nat}
theorem leastCost_eq (bg : Background K) (G : Fin n → Fin n → Prop)
    (sym : ∀ i j, G i j → G j i) :
    leastCost (allCost K G) = minRoots K (List.finRange n) G := by
  let l := List.finRange n
  have nd : l.Nodup := List.nodup_finRange _
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  have spec := bg.spectral l nd full
  have min := goodMin bg l nd full G sym
  apply leastCost_of_min
  · obtain ⟨X,hx,eq⟩ := attains l G _ _ min
    refine ⟨X,(valid_iff_all l nd full spec G X).mp hx,?_⟩
    rw [← eq]
    exact counts_rootNumber l nd full (positive_of_cover l spec) X hx.1.1
  · rintro b ⟨X,hx,c⟩
    rw [← rootNumber_eq l X b c]
    exact min.1 X ((valid_iff_all l nd full spec G X).mpr hx)
theorem allSaving_eq (bg : Background K) (G : Fin n → Fin n → Prop)
    (sym : ∀ i j, G i j → G j i) : allSaving K G = saving K G := by
  unfold allSaving saving
  rw [leastCost_eq bg G sym]
theorem H3_all (bg : Background K) (m : Nat) (G : Fin (m+1) → Fin (m+1) → Prop)
    (v : Fin (m+1)) (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬G i i)
    (hm : 1 ≤ m) :
    allSaving K (erasedGraph G v) ≤ allSaving K G ∧
    (allSaving K (erasedGraph G v) = allSaving K G →
      ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ allSaving K G) := by
  have sg : ∀ i j, erasedGraph G v i j → erasedGraph G v j i :=
    fun i j => sym (skipV v i) (skipV v j)
  rw [allSaving_eq bg G sym, allSaving_eq bg _ sg]
  exact H3 bg m G v sym loopless hm
end NG.Release
end
section
namespace Combined
open Augment NG.Release LongPathDegree
open SixBase (Complement)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
private theorem complSy {n : Nat} (G : GraphRel n) (sy : LongPathDegree.GraphSym G) :
    LongPathDegree.GraphSym (Complement G) :=
  fun i j h => ⟨h.1.symm,fun b => h.2 (sy j i b)⟩
noncomputable def q (K : Type) [Zero K] [One K] [Add K] [Mul K] {n : Nat} (G : GraphRel n) :=
  leastCost (fun d => ∃ A : Mat (Fin n) K, exactGraph G A ∧ Counts (List.finRange n) A d)
theorem q_lower (bg : Background K) {n : Nat} (G : GraphRel n)
    (A : Mat (Fin n) K) (h : exactGraph G A) :
    q K G ≤ rootNumber (List.finRange n) A := by
  let l := List.finRange n
  let p := fun d => ∃ X : Mat (Fin n) K, exactGraph G X ∧ Counts l X d
  have nd : l.Nodup := List.nodup_finRange _
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  have pos := positive_of_cover l (bg.spectral l nd full)
  have hp : p (rootNumber l A) := ⟨A,h,counts_rootNumber l nd full pos A h.1⟩
  obtain ⟨a,ha,le⟩ := attainedNat p _ hp
  change leastCost p ≤ rootNumber l A
  rw [leastCost_of_min p a ha le]
  exact le _ hp
theorem H1a (bg : Background K) {n : Nat} (hn : 1 ≤ n)
    (G : GraphRel n) (sy : LongPathDegree.GraphSym G) : q K G + allSaving K G ≤ n := by
  rw [allSaving_eq bg G sy]
  let u := finEnumeration n hn
  have pos := positive_of_cover _ (bg.spectral _ u.nd u.full)
  exact comparison _ _ u pos G _ (counts_rootNumber _ u.nd u.full pos) _ _
    (q_lower bg G) (goodMin bg _ u.nd u.full G sy)
theorem H4 (bg : Background K) (cycles : CycleInput K)
    (n : Nat) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (hn : 7 ≤ n) (hs : 1 ≤ allSaving K G) (hn2 : 2 * allSaving K G + 3 ≤ n) :
    ∃ (v : Fin n) (f : Fin (n-1-allSaving K G) → Fin n),
      (∀ i j, f i = f j → i = j) ∧ ∀ i, Complement G v (f i) := by
  rw [allSaving_eq bg G sy] at hs hn2 ⊢
  cases n with
  | zero => omega
  | succ m =>
    have es (x : Fin (m+1)) : LongPathDegree.GraphSym (erasedGraph G x) :=
      fun i j => sy (skipV x i) (skipV x j)
    have el (x : Fin (m+1)) : NoLoops (erasedGraph G x) := fun i => lo (skipV x i)
    let d := fun x => saving K (erasedGraph G x)
    have deleted : DeletedCycles G d :=
      deletionTransport d skipV skipV_covers
        (fun x => (cycles m (by omega) _ (es x) (el x)).1)
    exact h4FromCyclesAndLift lo sy (fun _ _ ne h => ⟨ne,h⟩)
      (cycles _ (by omega) G sy lo) d
      (fun x => NG.Release.H3 bg m G x sy lo (by omega)) deleted hn hs hn2
variable [Sub K] (D : SixBase.Domain K)
def SixTransfer (D : SixBase.Domain K) :=
  ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G → SixBase.SubgraphLaw D G (saving K G)
private theorem seed (transfer : SixTransfer D) (G : GraphRel 6)
    (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    6 ≤ saving K G + saving K (Complement G) + 2 :=
  SixBase.six_spectral D (fun {i j} => sy i j) (transfer G sy lo)
    (transfer _ (complSy G sy) (fun i h => h.1 rfl))
theorem H2 (bg : Background K) (transfer : SixTransfer D) (G : GraphRel 6)
    (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    6 ≤ allSaving K G + allSaving K (Complement G) + 2 := by
  rw [allSaving_eq bg G sy, allSaving_eq bg _ (complSy G sy)]
  exact seed D transfer G sy lo
theorem strong (bg : Background K) (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    n ≤ allSaving K G + allSaving K (Complement G) + 2 := by
  rw [allSaving_eq bg G sy, allSaving_eq bg _ (complSy G sy)]
  exact Combined.total bg cycles (seed D transfer) n hn G sy lo
theorem H1b (bg : Background K) (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (hz : allSaving K G = 0) : n ≤ allSaving K (Complement G) + 2 := by
  have h := strong D bg cycles transfer hn G sy lo
  rw [hz, Nat.zero_add] at h
  exact h
theorem q_sum (bg : Background K) (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 := by
  have h := strong D bg cycles transfer hn G sy lo
  have red := H1a bg (by omega) G sy
  have blue := H1a bg (by omega) _ (complSy G sy)
  omega
end Combined
end
section
namespace LongPathDegree
namespace Fringe
variable {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
def Rich (R : GraphRel n) (p : Fin m → Fin n) (k : Nat) (v : Fin n) :=
  AtLeast k (fun j : Fin m => R v (p j))
private theorem bound {a b : Nat} (f : Fin a → Fin b) (hf : Inj f) : a ≤ b := by
  have aux (l : List (Fin a)) (nd : l.Nodup) : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro h
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      exact hx (hf _ _ he ▸ hy)
  have h := (aux _ (List.nodup_finRange a)).length_le_of_subset
    (l₂ := List.finRange b) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using h
private theorem meet {a b : Nat} {f : Fin a → Fin m} {g : Fin b → Fin m}
    (hf : Inj f) (hg : Inj g) (big : m < a+b) : ∃ i j, f i = g j := by
  apply Classical.byContradiction
  intro no
  let u : Fin (a+b) → Fin m := fun i =>
    if h : i.val < a then f ⟨i.val,h⟩ else g ⟨i.val-a,by omega⟩
  apply Nat.not_le_of_lt big
  apply bound u
  intro i j hij
  dsimp only [u] at hij
  split at hij <;> split at hij
  · exact Fin.ext (congrArg (Fin.val (n:=a)) (hf _ _ hij))
  · exact False.elim (no ⟨_,_,hij⟩)
  · exact False.elim (no ⟨_,_,hij.symm⟩)
  · have := congrArg Fin.val (hg _ _ hij)
    simp only at this
    exact Fin.ext (by omega)
theorem rich_common {x y : Fin n} (h : Rich R p k x) (g : Rich R p k y)
    (big : m < 2*k) : ∃ z, R x z ∧ R y z := by
  obtain ⟨f,hi,hf⟩ := h
  obtain ⟨t,hj,ht⟩ := g
  obtain ⟨i,j,e⟩ := meet hi hj (by omega)
  exact ⟨p (t j), e ▸ hf i, ht j⟩
theorem rich_transport {u : Fin m → Fin n} (hp : Inj p) (hu : Inj u)
    (sub : ∀ i, ∃ j, u i = p j) {x : Fin n} (h : Rich R p k x) :
    Rich R u k x := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice sub
  have fi : Inj f := by
    intro i j eq
    apply hu
    rw [hf i,hf j,eq]
  have all (a : Fin m) : ∃ i, u i = p a := by
    have ci : Inj (fun _ : Fin 1 => a) := fun i j _ => Fin.ext (by omega)
    obtain ⟨i,j,e⟩ := meet fi ci (by omega)
    exact ⟨i, (hf i).trans (congrArg p e)⟩
  obtain ⟨g,gi,ge⟩ := h
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => all (g i))
  refine ⟨b,?_,?_⟩
  · intro i j e
    apply gi
    apply hp
    rw [←hb i,←hb j,e]
  · intro i
    rw [hb]
    exact ge i
def Start (R : GraphRel n) (p : Fin m → Fin n) (x : Fin n) :=
  (∀ (u : Fin m → Fin n), VertexPath R u → (∀ i, ∃ j, u i = p j) →
    (∀ i : Fin m, i.val+1 = m → u i = p i) →
    ∀ z : Fin m, z.val = 0 → u z = x → False) → False
theorem dense_start (hdeg : MinDeg R (fun _ => True) k)
    (closed : ∀ (u : Fin m → Fin n), VertexPath R u → (∀ i, ∃ j, u i = p j) →
      (∀ i : Fin m, i.val+1 = m → u i = p i) →
      ∀ z : Fin m, z.val = 0 → ∀ x : Fin n, R (u z) x → ∃ j, p j = x)
    {v} (h : Start R p v) : Rich R p k v := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro u hu sub last z hz eq
  subst v
  obtain ⟨g,gi,ge⟩ := hdeg (u z) trivial
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => closed u hu sub last z hz _ (ge i).1)
  apply bad
  refine ⟨b,?_,?_⟩
  · intro i j e
    apply gi
    rw [←hb i,←hb j,e]
  · intro i
    rw [hb]
    exact (ge i).1
end Fringe
end LongPathDegree
end
section
namespace LongPathDegree
namespace Repair
private theorem mapNodup {α β : Type} {f : α → β} (hf : Inj f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact hx (hf _ _ he ▸ hy)
private theorem cardLe {k n : Nat} (f : Fin k → Fin n) (hf : Inj f) : k ≤ n := by
  have h := (mapNodup hf (List.nodup_finRange k)).length_le_of_subset
    (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using h
private theorem count {k n : Nat} {f : Fin k → Nat} (hf : Inj f)
    (hb : ∀ i, f i < n) : k ≤ n :=
  cardLe (fun i => ⟨f i, hb i⟩) (fun i j h => hf i j (congrArg Fin.val h))
variable {l k : Nat}
private theorem countPair (S T : Fin k → Nat) (hS : Inj S) (hT : Inj T)
    (hne : ∀ i j, S i ≠ T j) (hs : ∀ i, S i < l) (ht : ∀ j, T j < l) :
    2*k ≤ l := by
  let f : Fin (2*k) → Nat := fun x =>
    if hx : x.val < k then S ⟨x.val, hx⟩ else T ⟨x.val-k, by omega⟩
  apply count (f:=f)
  · intro i j he
    dsimp only [f] at he
    split at he <;> split at he
    · have e := congrArg Fin.val (hS _ _ he)
      exact Fin.ext e
    · exact False.elim (hne _ _ he)
    · exact False.elim (hne _ _ he.symm)
    · have e := congrArg Fin.val (hT _ _ he)
      simp only at e
      exact Fin.ext (by omega)
  · intro i
    dsimp only [f]
    split
    · exact hs _
    · exact ht _
variable {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
theorem bridge (hn : NoLoops R) (a b : Fin m) (gap : b.val = a.val+1)
    (ha : AtLeast k (fun j : Fin m => R (p a) (p j)))
    (hb : AtLeast k (fun j : Fin m => R (p b) (p j))) (big : 2*k > m) :
    ∃ i j : Fin m, j.val = i.val+1 ∧ i ≠ a ∧ R (p a) (p i) ∧ R (p b) (p j) := by
  obtain ⟨f,hf,haf⟩ := ha
  obtain ⟨g,hg,hbg⟩ := hb
  have fa (i : Fin k) : f i ≠ a := by
    intro h
    have e : R (p a) (p (f i)) := haf i
    rw [h] at e
    exact hn _ e
  have gb (j : Fin k) : g j ≠ b := by
    intro h
    have e : R (p b) (p (g j)) := hbg j
    rw [h] at e
    exact hn _ e
  let S (i : Fin k) := (f i).val
  let T (j : Fin k) := if (g j).val = 0 then a.val else (g j).val-1
  have injS : Inj S := fun i j h => hf i j (Fin.ext h)
  have injT : Inj T := by
    intro i j h
    have gi := gb i
    have gj := gb j
    apply hg
    apply Fin.ext
    dsimp only [T] at h
    split at h <;> split at h <;> omega
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt big
  apply countPair S T injS injT
  · intro i j e
    have ne := fa i
    dsimp only [S,T] at e
    split at e
    · exact ne (Fin.ext e)
    · exact no ⟨f i,g j,by omega,ne,haf i,hbg j⟩
  · intro i; exact (f i).isLt
  · intro j
    unfold T
    split <;> omega
def FixedEnds (p q : Fin m → Fin n) : Prop :=
  (∀ i : Fin m, i.val = 0 → q i = p i) ∧
  (∀ i : Fin m, i.val+1 = m → q i = p i) ∧
  (∀ x : Fin n, (∃ i, q i = x) ↔ ∃ i, p i = x)
theorem swap (hs : GraphSym R) (hi : Inj p) (a b c d : Fin m)
    (hab : b.val = a.val+1) (hcd : d.val = c.val+1) (lt : a.val < c.val)
    (ac : R (p a) (p c)) (bd : R (p b) (p d))
    (rest : ∀ i j : Fin m, j.val = i.val+1 → i ≠ a → i ≠ c → R (p i) (p j)) :
    ∃ q : Fin m → Fin n, VertexPath R q ∧ FixedEnds p q := by
  let f : Fin m → Fin m := fun i =>
    if h : i.val ≤ a.val ∨ c.val < i.val then i else
      ⟨b.val+c.val-i.val,by omega⟩
  have out (i : Fin m) (h : i.val ≤ a.val ∨ c.val < i.val) : f i = i :=
    dif_pos h
  have inv (i : Fin m) (h : a.val < i.val ∧ i.val ≤ c.val) :
      (f i).val = b.val+c.val-i.val := by
    dsimp only [f]
    rw [dif_neg (by omega)]
  have twice (i : Fin m) : f (f i) = i := by
    by_cases h : i.val ≤ a.val ∨ c.val < i.val
    · rw [out i h,out i h]
    have e := inv i (by omega)
    apply Fin.ext
    rw [inv (f i) (by omega)]
    omega
  have rev (i j : Fin m) (e : f i = f j) : i = j :=
    (twice i).symm.trans ((congrArg f e).trans (twice j))
  refine ⟨fun i => p (f i),⟨fun i j e => rev i j (hi _ _ e),?_⟩,?_,?_,?_⟩
  · intro i j ij
    change R (p (f i)) (p (f j))
    by_cases eq : i = a
    · subst i
      have e : f j = c := Fin.ext (by rw [inv j (by omega)]; omega)
      rw [out a (by omega),e]
      exact ac
    by_cases eq' : i = c
    · subst i
      have e : f c = b := Fin.ext (by rw [inv c (by omega)]; omega)
      rw [e,out j (by omega),show j=d from Fin.ext (by omega)]
      exact bd
    by_cases h : i.val < a.val ∨ c.val < i.val
    · rw [out i (by omega),out j (by omega)]
      exact rest i j ij eq eq'
    have ei := inv i (by omega)
    have ej := inv j (by omega)
    exact hs _ _ (rest (f j) (f i) (by omega) (by omega) (by omega))
  · intro i h
    exact congrArg p (out i (by omega))
  · intro i h
    exact congrArg p (out i (by omega))
  · intro x
    constructor
    · rintro ⟨i,e⟩
      exact ⟨f i,e⟩
    · rintro ⟨i,e⟩
      exact ⟨f i,(congrArg p (twice i)).trans e⟩
end Repair
theorem repairPath {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hn : NoLoops R) (hs : GraphSym R) (hi : Inj p) (a b : Fin m)
    (gap : b.val = a.val+1)
    (rest : ∀ i j : Fin m, j.val = i.val+1 → i ≠ a → R (p i) (p j))
    (ha : AtLeast k (fun j : Fin m => R (p a) (p j)))
    (hb : AtLeast k (fun j : Fin m => R (p b) (p j))) (big : 2*k > m) :
    ∃ q : Fin m → Fin n, VertexPath R q ∧
      (∀ i : Fin m, i.val = 0 → q i = p i) ∧
      (∀ i : Fin m, i.val+1 = m → q i = p i) ∧
      (∀ x : Fin n, (∃ i, q i = x) ↔ ∃ i, p i = x) := by
  obtain ⟨i,j,ij,ne,e1,e2⟩ := Repair.bridge (p:=p) hn a b gap ha hb big
  by_cases lt : a.val < i.val
  · exact Repair.swap hs hi a b i j gap ij lt e1 e2 (fun u v e h _ => rest u v e h)
  · exact Repair.swap hs hi i j a b ij gap (by omega) (hs _ _ e1) (hs _ _ e2)
      (fun u v e _ h => rest u v e h)
end LongPathDegree
end
section
namespace LongPathDegree
theorem rotateSuffixFixed {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hs : GraphSym R) (h : VertexPath R p) (z i j : Fin m)
    (hz : z.val = 0) (hj : j.val = i.val+1) (e : R (p z) (p j)) :
    ∃ u : Fin m → Fin n, VertexPath R u ∧ (∀ a, ∃ b, u a = p b) ∧
      u z = p i ∧ (∀ a : Fin m, j.val ≤ a.val → u a = p a) := by
  let f : Fin m → Fin m := fun a =>
    ⟨if a.val ≤ i.val then i.val - a.val else a.val, by split <;> omega⟩
  have fz : f z = i := Fin.ext (by dsimp only [f]; split <;> omega)
  have fixed (a : Fin m) (ha : j.val ≤ a.val) : f a = a :=
    Fin.ext (by dsimp only [f]; split <;> omega)
  refine ⟨fun a => p (f a), ⟨?_, ?_⟩, fun a => ⟨f a, rfl⟩,
    congrArg p fz, fun a ha => congrArg p (fixed a ha)⟩
  · intro a b hab
    have eq := congrArg Fin.val (h.1 (f a) (f b) hab)
    dsimp only [f] at eq
    split at eq <;> split at eq <;> exact Fin.ext (by omega)
  · intro a b hab
    change R (p (f a)) (p (f b))
    by_cases left : b.val ≤ i.val
    · apply hs
      apply h.2
      dsimp only [f]
      rw [if_pos (show a.val ≤ i.val by omega), if_pos left]
      omega
    · rw [fixed b (by omega)]
      by_cases right : j.val ≤ a.val
      · rw [fixed a right]
        exact h.2 _ _ hab
      · have fa : f a = z := Fin.ext (by dsimp only [f]; split <;> omega)
        have bj : b = j := Fin.ext (by omega)
        rw [fa, bj]
        exact e
theorem rotateFirst {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hs : GraphSym R) (h : VertexPath R p) (z i j : Fin m)
    (hz : z.val = 0) (hj : j.val = i.val+1) (e : R (p z) (p j)) :
    ∃ u : Fin m → Fin n, VertexPath R u ∧ (∀ a, ∃ b, u a = p b) ∧
      (∀ a : Fin m, a.val+1 = m → u a = p a) ∧ u z = p i := by
  obtain ⟨u,hu,sub,start,fix⟩ := rotateSuffixFixed hs h z i j hz hj e
  exact ⟨u,hu,sub,fun a ha => fix a (by omega),start⟩
theorem swapFirst {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hs : GraphSym R) (h : VertexPath R p) (z o t : Fin m)
    (hz : z.val = 0) (ho : o.val = 1) (ht : t.val = 2) (e : R (p z) (p t)) :
    ∃ u : Fin m → Fin n, VertexPath R u ∧ (∀ a, ∃ b, u a = p b) ∧
      u z = p o ∧ (∀ a : Fin m, 2 ≤ a.val → u a = p a) := by
  obtain ⟨u,hu,sub,start,fix⟩ := rotateSuffixFixed hs h z o t hz (by omega) e
  exact ⟨u,hu,sub,start,fun a ha => fix a (by omega)⟩
end LongPathDegree
end
section
namespace LongPathDegree.Fringe
variable {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
def chord (R : GraphRel n) (a b : Fin n) : GraphRel n :=
  fun x y => R x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
theorem chord_sym (hs : GraphSym R) (a b : Fin n) : GraphSym (chord R a b) := by
  intro x y e
  rcases e with h | ⟨h,g⟩ | ⟨h,g⟩
  · exact Or.inl (hs _ _ h)
  · exact Or.inr (Or.inr ⟨g,h⟩)
  · exact Or.inr (Or.inl ⟨g,h⟩)
theorem chord_path (hp : VertexPath R p) (a b : Fin n) :
    VertexPath (chord R a b) p :=
  ⟨hp.1, fun i j eq => Or.inl (hp.2 i j eq)⟩
theorem unchord (hn : NoLoops R) (hs : GraphSym R) (hp : VertexPath R p)
    (big : m < 2*k) {a b : Fin n} (ha : Rich R p k a) (hb : Rich R p k b)
    (u : Fin m → Fin n) (hu : VertexPath (chord R a b) u)
    (sub : ∀ i, ∃ j, u i = p j) (last : ∀ i : Fin m, i.val+1 = m → u i = p i)
    (z : Fin m) (hz : z.val = 0) :
    Start R p (u z) := by
  intro no
  have bad : ∃ i j : Fin m, j.val = i.val+1 ∧ ¬ R (u i) (u j) := by
    apply Classical.byContradiction
    intro none
    exact no u ⟨hu.1, fun i j eq => Classical.byContradiction fun h => none ⟨i,j,eq,h⟩⟩
      sub last z hz rfl
  obtain ⟨i,j,e,h⟩ := bad
  have gap := Or.resolve_left (hu.2 _ _ e) h
  have pair : Rich R p k (u i) ∧ Rich R p k (u j) := by
    rcases gap with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]; exact ⟨ha,hb⟩
    · rw [x,y]; exact ⟨hb,ha⟩
  have rest (s t : Fin m) (st : t.val = s.val+1) (ne : s ≠ i) : R (u s) (u t) := by
    rcases hu.2 s t st with ok|⟨x,y⟩|⟨x,y⟩
    · exact ok
    · rcases gap with ⟨v,w⟩|⟨v,w⟩
      · exact False.elim (ne (hu.1 _ _ (x.trans v.symm)))
      · have := hu.1 _ _ (x.trans w.symm)
        have := hu.1 _ _ (y.trans v.symm)
        omega
    · rcases gap with ⟨v,w⟩|⟨v,w⟩
      · have := hu.1 _ _ (x.trans w.symm)
        have := hu.1 _ _ (y.trans v.symm)
        omega
      · exact False.elim (ne (hu.1 _ _ (x.trans v.symm)))
  obtain ⟨q,hq,first,finish,same⟩ := repairPath hn hs hu.1 i j e rest
    (rich_transport hp.1 hu.1 sub pair.1) (rich_transport hp.1 hu.1 sub pair.2) big
  refine no q hq ?_ (fun r hr => (finish _ hr).trans (last _ hr)) z hz (first _ hz)
  intro r
  obtain ⟨a',ha'⟩ := (same (q r)).mp ⟨r,rfl⟩
  rw [←ha']
  exact sub a'
theorem earlier (hn : NoLoops R) (hs : GraphSym R) (hp : VertexPath R p)
    (big : m < 2*k) (reach : ∀ v, Start R p v → Rich R p k v)
    (z : Fin m) (hz : z.val = 0) (rz : Rich R p k (p z))
    (i j : Fin m) (ij : i.val ≤ j.val) (rj : Rich R p k (p j)) :
    Rich R p k (p i) := by
  have descend (a b : Fin m) (ab : b.val = a.val+1) (rb : Rich R p k (p b)) :
      Rich R p k (p a) := by
    obtain ⟨u,hu,sub,last,first⟩ := rotateFirst (chord_sym hs _ _)
      (chord_path hp (p z) (p b)) z a b hz ab (Or.inr (Or.inl ⟨rfl,rfl⟩))
    rw [←first]
    exact reach _ (unchord hn hs hp big rz rb u hu sub last z hz)
  suffices ∀ d : Nat, ∀ a : Fin m, a.val+d = j.val → Rich R p k (p a) from
    this (j.val-i.val) i (by omega)
  intro d
  induction d with
  | zero =>
    intro a e
    rwa [show a = j from Fin.ext (by omega)]
  | succ d ih =>
    intro a e
    exact descend a ⟨a.val+1,by omega⟩ rfl (ih _ (by simp only; omega))
end LongPathDegree.Fringe
end
section
namespace LongPathDegree
theorem prefixPath {n l k : Nat} {R : GraphRel n} {p : Fin l → Fin n}
    (hn : NoLoops R) (hs : GraphSym R) (h : Longest R (fun _ => True) p)
    (hk : 2 ≤ k)
    (noc : ∀ (c : Nat) (r : Fin c → Fin n), VertexCycle R r → c < 2*k)
    (hdeg : MinDeg R (fun _ => True) k) :
    ∃ (m : Nat) (q : Fin m → Fin n), 3 ≤ m ∧ m < 2*k ∧ VertexPath R q ∧
      (∀ (u : Fin m → Fin n), VertexPath R u → (∀ i, ∃ j, u i = q j) →
      (∀ i : Fin m, i.val+1 = m → u i = q i) →
      ∀ z : Fin m, z.val = 0 → ∀ x : Fin n, R (u z) x → ∃ j, q j = x) := by
  have hl : 3 ≤ l := by
    have hl1 := h.1
    obtain ⟨f,hi,hf⟩ := firstNeighbors hn hs h hdeg ⟨0,by omega⟩ rfl
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    have ne : f a ≠ f b := fun e => Nat.zero_ne_one (congrArg Fin.val (hi _ _ e))
    have ha := (hf a).1
    have hb := (hf b).1
    omega
  let m := min l (2*k-1)
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hml : m ≤ l := Nat.min_le_left _ _
  let inc : Fin m → Fin l := fun i => ⟨i.val, by omega⟩
  let q := fun i => p (inc i)
  have hp := h.2.1
  have hq : VertexPath R q := by
    refine ⟨?_, fun i j e => hp.2 (inc i) (inc j) e⟩
    exact fun i j eq => Fin.ext (congrArg (fun x : Fin l => x.val) (hp.1 (inc i) (inc j) eq))
  refine ⟨m,q,hm,by dsimp [m]; omega,hq,?_⟩
  intro u hu sub ends z hz x hx
  let w : Fin l → Fin n := fun i => if a : i.val < m then u ⟨i.val,a⟩ else p i
  have separate (i : Fin m) (j : Fin l) (hj : ¬ j.val < m) : u i ≠ p j := by
    intro e
    obtain ⟨a,ha⟩ := sub i
    have eq := congrArg Fin.val (hp.1 (inc a) j (ha.symm.trans e))
    change a.val = j.val at eq
    omega
  have hw : VertexPath R w := by
    constructor
    · intro i j e
      dsimp only [w] at e
      split at e <;> split at e
      · exact Fin.ext (congrArg (fun x : Fin m => x.val) (hu.1 _ _ e))
      · exact False.elim (separate _ _ (by assumption) e)
      · exact False.elim (separate _ _ (by assumption) e.symm)
      · exact hp.1 _ _ e
    · intro i j e
      dsimp only [w]
      split <;> split
      · exact hu.2 _ _ e
      · rename_i hi hj
        rw [ends ⟨i.val,hi⟩ (by simp only; omega)]
        exact hp.2 i j e
      · omega
      · exact hp.2 _ _ e
  have longest : Longest R (fun _ => True) w := ⟨h.1,hw,fun _ => True.intro,h.2.2.2⟩
  have wz : w (inc z) = u z := by
    dsimp only [w,inc]
    rw [dif_pos z.isLt]
  have back : R x (w (inc z)) := by rw [wz]; exact hs _ _ hx
  obtain ⟨j,hj⟩ := firstOn longest (inc z) hz x True.intro back
  by_cases early : j.val < m
  · dsimp only [w] at hj
    rw [dif_pos early] at hj
    obtain ⟨a,ha⟩ := sub ⟨j.val,early⟩
    exact ⟨a,ha.symm.trans hj⟩
  have iz : (inc z).val = 0 := hz
  obtain ⟨r,hr,_⟩ := finiteSegment hw (inc z) j (by omega) (by rw [hj]; exact back)
  have hc := noc _ r hr
  dsimp only [m] at early
  omega
end LongPathDegree
end
section
namespace LongPathDegree
open Fringe
variable {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
theorem freeNeighbor (hp : Inj p) (big : m < 2*k)
    (nt : ∀ (v : Fin n), ¬ AtLeast k (fun y => R v y ∧ ∃ w, R v w ∧ R y w))
    {a : Fin n} (ra : Rich R p k a) :
    ∃ j, R a (p j) ∧ ¬ Rich R p k (p j) ∧ ¬ (∃ w, R a w ∧ R (p j) w) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨g,gi,ge⟩ := (show AtLeast k (fun i => R a (p i)) from ra)
  apply nt a
  refine ⟨fun i => p (g i),fun i j e => gi _ _ (hp _ _ e),?_⟩
  intro i
  refine ⟨ge i,?_⟩
  apply Classical.byContradiction
  intro bad
  exact no ⟨g i,ge i,fun ri => bad (rich_common ra ri big),bad⟩
theorem singleCycle {n k : Nat} {R : GraphRel n} (hn : NoLoops R) (hs : GraphSym R) (hk : 2 ≤ k)
    (ne : ∃ _x : Fin n, True) (hdeg : MinDeg R (fun _ => True) k)
    (noc : ∀ (c : Nat) (r : Fin c → Fin n), VertexCycle R r → c < 2*k)
    (nt : ∀ (v : Fin n), ¬ AtLeast k (fun y => R v y ∧ ∃ w, R v w ∧ R y w)) : False := by
  obtain ⟨l,q,long⟩ := longestPath R (fun _ => True) ne
  obtain ⟨m,u,hm,big,hp,closed⟩ := prefixPath hn hs long hk noc hdeg
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hz : z.val = 0 := rfl
  have ho : o.val = 1 := rfl
  have ht : t.val = 2 := rfl
  have reach (v) (s : Start R u v) : Rich R u k v := dense_start hdeg closed s
  have rz : Rich R u k (u z) :=
    reach _ (fun no => no u hp (fun i => ⟨i,rfl⟩) (fun _ _ => rfl) z hz rfl)
  have down := earlier hn hs hp big reach z hz rz
  obtain ⟨x,zx,nx,free⟩ := freeNeighbor hp.1 big nt rz
  have xo : x ≠ o := by
    intro eq
    subst x
    obtain ⟨g,gi,ge⟩ := rz
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    have other : ∃ y : Fin m, y ≠ o ∧ R (u z) (u y) := by
      by_cases e : g i = o
      · exact ⟨g j,fun h => (show j ≠ i from by dsimp [j,i]; omega) (gi _ _ (h.trans e.symm)),ge j⟩
      · exact ⟨g i,e,ge i⟩
    obtain ⟨y,yo,zy⟩ := other
    have yz : y ≠ z := by intro eq; subst y; exact hn _ zy
    let d : Fin m := ⟨y.val-1,by omega⟩
    obtain ⟨b,hb,sub,last,first⟩ := rotateFirst hs hp z d y hz (by dsimp [d]; omega) zy
    have rd : Rich R u k (u d) := reach _ (fun no => no b hb sub last z hz first)
    exact nx (down o d (by dsimp [d]; omega) rd)
  have xz : x ≠ z := by intro eq; subst x; exact hn _ zx
  let d : Fin m := ⟨x.val-1,by omega⟩
  have dx : x.val = d.val+1 := by dsimp [d]; omega
  obtain ⟨b,hb,sub,last,first⟩ := rotateFirst hs hp z d x hz dx zx
  have rd : Rich R u k (u d) := reach _ (fun no => no b hb sub last z hz first)
  have ro := down o d (by omega) rd
  have zo : R (u z) (u o) := hp.2 _ _ (by omega)
  have ox : ¬ R (u o) (u x) := fun e => free ⟨u o,zo,hs _ _ e⟩
  have rt := down t d (by
    have h : x.val ≠ 2 := fun e => ox (hp.2 _ _ (by omega))
    omega) rd
  obtain ⟨y,oy,ny,_⟩ := freeNeighbor hp.1 big nt ro
  have xy : x.val < y.val := by
    have ne : y ≠ x := by intro eq; subst y; exact ox oy
    have ge : ¬ y.val ≤ d.val := fun e => ny (down _ _ e rd)
    omega
  have sh := chord_sym hs (u z) (u t)
  obtain ⟨v,hv,vs,vz,vf⟩ := swapFirst sh (chord_path hp _ _) z o t hz ho ht
    (Or.inr (Or.inl ⟨rfl,rfl⟩))
  let r : Fin m := ⟨y.val-1,by omega⟩
  have ry : y.val = r.val+1 := by dsimp [r]; omega
  have e : chord R (u z) (u t) (v z) (v y) := by
    rw [vz,vf y (by omega)]
    exact Or.inl oy
  obtain ⟨w,hw,ws,wl,wz⟩ := rotateFirst sh hv z r y hz ry e
  have subw (i) : ∃ j, w i = u j := by
    obtain ⟨a,ha⟩ := ws i
    rw [ha]
    exact vs a
  have lastw (i : Fin m) (hi : i.val+1 = m) : w i = u i :=
    (wl i hi).trans (vf i (by omega))
  have h := reach _ (unchord hn hs hp big rz rt w hw subw lastw z hz)
  rw [wz,vf r (by omega)] at h
  exact nx (down _ _ (by omega) h)
end LongPathDegree
end
section
namespace Combined.One
open Augment NG.Release LongPathDegree
open SixBase (Complement)
private theorem omitIndex {k : Nat} (hk : 1 ≤ k) (x : Fin k) :
    ∃ f : Fin (k-1) → Fin k, (∀ i j, f i = f j → i = j) ∧ ∀ i, f i ≠ x := by
  let f : Fin (k-1) → Fin k := fun i =>
    ⟨if i.val < x.val then i.val else i.val + 1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> split at a <;> omega
  · intro i h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> omega
private theorem obstruction {n k s t : Nat}
    (R B : Fin n → Fin n → Prop)
    (swap : ∀ i j, i ≠ j → ¬ B i j → R i j)
    (sym : ∀ i j, R i j → R j i)
    (v : Fin n) (f : Fin k → Fin n)
    (hf : ∀ i j, f i = f j → i = j) (hB : ∀ i, B v (f i))
    (hs : 1 ≤ s) (ht : s ≤ t) (hk : t+2 ≤ k)
    (blue : ∀ (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, B v (g i) ∧ ∃ w, B v w ∧ B (g i) w) → a ≤ t)
    (red : ∀ (u : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, R u (g i) ∧ ∃ w, R u w ∧ R (g i) w) → a ≤ s) : False := by
  classical
  have gap : ∀ (a : Nat) (g : Fin a → Fin k), t < a →
      (∀ i j, g i = g j → i = j) →
      ∃ i, ∀ j, g i ≠ j → R (f (g i)) (f j) := by
    intro a g ha hgi
    apply Classical.byContradiction
    intro bad
    apply (Nat.not_le_of_lt ha)
    refine blue a (fun i => f (g i)) (fun i j h => hgi i j (hf _ _ h)) ?_
    intro i
    refine ⟨hB _, ?_⟩
    apply Classical.byContradiction
    intro hn
    apply bad
    refine ⟨i, ?_⟩
    intro j hij
    exact swap _ _ (fun he => hij (hf _ _ he)) (fun hb => hn ⟨f j, hB j, hb⟩)
  obtain ⟨y, hy⟩ := gap k (fun i => i) (by omega) (fun _ _ h => h)
  obtain ⟨p, hp, hpy⟩ := omitIndex (by omega) y
  obtain ⟨z, hz⟩ := gap (k-1) p (by omega) hp
  have ry : ∀ i, R (f y) (f (p i)) := fun i => hy _ (hpy i).symm
  have rz : ∀ i, i ≠ z → R (f (p z)) (f (p i)) :=
    fun i h => hz _ (fun he => h (hp _ _ he.symm))
  obtain ⟨q, _, hqz⟩ := omitIndex (by omega) z
  apply Nat.not_le_of_lt (show s < k-1 by omega)
  refine red (f y) (k-1) (fun i => f (p i))
    (fun i j h => hp _ _ (hf _ _ h)) ?_
  intro i
  refine ⟨ry i, ?_⟩
  by_cases hi : i = z
  · subst i
    let j : Fin (k-1-1) := ⟨0, by omega⟩
    exact ⟨f (p (q j)), ry _, rz _ (hqz _)⟩
  · exact ⟨f (p z), ry z, sym _ _ (rz i hi)⟩
private theorem complement_sym {n : Nat} (G : GraphRel n) (sy : LongPathDegree.GraphSym G) :
    LongPathDegree.GraphSym (Complement G) :=
  fun x y e => ⟨Ne.symm e.1, fun h => e.2 (sy y x h)⟩
private theorem complement_inv {n : Nat} (G : GraphRel n) (lo : NoLoops G) :
    Complement (Complement G) = G := by
  funext i j
  apply propext
  constructor
  · intro h
    exact Classical.byContradiction fun no => h.2 ⟨h.1,no⟩
  · intro h
    refine ⟨?_,fun bad => bad.2 h⟩
    intro e
    subst j
    exact lo i h
private theorem complement_delete {m : Nat} (G : GraphRel (m+1)) (v : Fin (m+1)) :
    Complement (erasedGraph G v) = erasedGraph (Complement G) v := by
  funext i j
  apply propext
  constructor
  · exact fun h => ⟨fun e => h.1 (skipV_inj v i j e),h.2⟩
  · exact fun h => ⟨fun e => h.1 (congrArg (skipV v) e),h.2⟩
abbrev Score := ∀ n : Nat, GraphRel n → Nat
def SingleBound (score : Score) :=
  ∀ n, 7 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
    ∀ (c : Nat) (p : Fin c → Fin n), VertexCycle G p → c/2 ≤ score n G
def Initial (score : Score) :=
  ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G →
    6 ≤ score 6 G + score 6 (Complement G) + 2
def LocalBound (score : Score) :=
  ∀ m, 6 ≤ m → ∀ (G : GraphRel (m+1)) (v : Fin (m+1)), LongPathDegree.GraphSym G → NoLoops G →
    score m (erasedGraph G v) ≤ score (m+1) G ∧
    (score m (erasedGraph G v) = score (m+1) G →
      ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ score (m+1) G)
private theorem forest_zero {n : Nat} {G : GraphRel n} (h : ∀ (c : Nat) (p : Fin c → Fin n), VertexCycle G p → c/2 ≤ 0) :
    ¬ LinearForest.VertexCycle G := by
  rintro ⟨k,hk,f,hi,edge⟩
  have c : VertexCycle G f :=
    ⟨hk,⟨fun _ _ e => hi e,fun i j e => edge i j (Or.inl e.symm)⟩,
      fun i j a b => edge i j (Or.inr ⟨a,b⟩)⟩
  have := h k f c
  omega
private theorem ordered (score : Score) (lift : LocalBound score)
    (cycles : SingleBound score)
    (m : Nat) (hm : 6 ≤ m)
    (ih : ∀ F : GraphRel m, LongPathDegree.GraphSym F → NoLoops F →
      m ≤ score _ F + score _ (Complement F) + 2)
    (G : GraphRel (m+1)) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (le : score _ G ≤ score _ (Complement G)) :
    m+1 ≤ score _ G + score _ (Complement G) + 2 := by
  let B := Complement G
  have bs := complement_sym G sy
  have bl : NoLoops B := fun i h => h.1 rfl
  have es (x : Fin (m+1)) : LongPathDegree.GraphSym (erasedGraph G x) :=
    fun i j => sy (skipV x i) (skipV x j)
  have el (x : Fin (m+1)) : NoLoops (erasedGraph G x) := fun i => lo (skipV x i)
  have red (x : Fin (m+1)) := lift m hm G x sy lo
  have blue (x : Fin (m+1)) := lift m hm B x bs bl
  apply Classical.byContradiction
  intro bad
  have del (x : Fin (m+1)) :
      score _ (erasedGraph G x) = score _ G ∧
      score _ (erasedGraph B x) = score _ B := by
    have h := ih (erasedGraph G x) (es x) (el x)
    rw [complement_delete] at h
    have h1 := (red x).1
    have h2 := (blue x).1
    dsimp only [B] at *
    omega
  have scores := cycles _ (by omega) G sy lo
  by_cases hz : score _ G = 0
  · rw [hz] at scores
    apply noHub G sy lo (by omega) (forest_zero scores)
    intro x a g inj hit
    have h : a ≤ score _ (Complement G) := (blue x).2 (del x).2 a g inj hit
    omega
  have mindeg : MinDeg G (fun _ => True) (score _ G + 1) := by
    intro v _
    have many : AtLeast (score _ G + 1) (G v) := by
      apply Classical.byContradiction
      intro low
      obtain ⟨f,hf,hv⟩ := complementEnumeration (B := B)
        (fun _ _ ne h => ⟨ne,h⟩) v low
      exact obstruction (s := score _ G) (t := score _ (Complement G)) G B
        (fun _ _ ne h => Classical.byContradiction fun no => h ⟨ne,no⟩)
        sy v f hf hv (by omega) le (by omega)
        ((blue v).2 (del v).2) (fun x => (red x).2 (del x).1)
    obtain ⟨f,hf,hv⟩ := many
    exact ⟨f,hf,fun i => ⟨hv i,True.intro⟩⟩
  refine LongPathDegree.singleCycle lo sy (by omega) ⟨⟨0,by omega⟩,True.intro⟩ mindeg ?_ ?_
  · intro c r hc
    have := scores c r hc
    omega
  · rintro v ⟨f,hf,hv⟩
    have := (red v).2 (del v).1 _ f hf hv
    omega
theorem graph_total (score : Score) (lift : LocalBound score)
    (cycles : SingleBound score) (base : Initial score) :
    ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
      n ≤ score _ G + score _ (Complement G) + 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hn G sy lo
    by_cases small : m = 5
    · subst m
      exact base G sy lo
    have hm : 6 ≤ m := by omega
    rcases Nat.le_total (score _ G) (score _ (Complement G)) with le|ge
    · exact ordered score lift cycles m hm (ih hm) G sy lo le
    · have eq := complement_inv G lo
      have t := ordered score lift cycles m hm (ih hm) (Complement G)
        (complement_sym G sy) (fun i h => h.1 rfl) (by rw [eq]; exact ge)
      rw [eq] at t
      omega
variable {K : Type} [Zero K] [One K] [Add K] [Mul K] [Neg K] [Scalar K]
noncomputable def spectralScore (K : Type) [Zero K] [One K] [Add K] [Mul K] : Score :=
  fun _ G => allSaving K G
def CycleInput (K : Type) [Zero K] [One K] [Add K] [Mul K] :=
  SingleBound (spectralScore K)
def BaseInput (K : Type) [Zero K] [One K] [Add K] [Mul K] :=
  Initial (spectralScore K)
theorem total (bg : Background K) (cycles : CycleInput K) (base : BaseInput K) :
    ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
      n ≤ allSaving K G + allSaving K (Complement G) + 2 := by
  have lift : LocalBound (spectralScore K) := by
    intro m hm G v sy lo
    exact H3_all bg m G v sy lo (by omega)
  exact graph_total (spectralScore K) lift cycles base
theorem q_sum (bg : Background K) (cycles : CycleInput K) (base : BaseInput K)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 := by
  have h := total bg cycles base n hn G sy lo
  have red := H1a bg (by omega) G sy
  have blue := H1a bg (by omega) _ (complement_sym G sy)
  omega
theorem q_sum_transfer [Sub K] (D : SixBase.Domain K) (bg : Background K)
    (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  q_sum bg cycles (H2 D bg transfer) hn G sy lo
end Combined.One
end
end
section
section
namespace Augment.Plane
open Scalar
variable {E K : Type} [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {Jet : (E → K) → (E → K) → Prop} {op : E → K → E → E}
def Reciprocal (op : E → K → E → E) (Jet : (E → K) → (E → K) → Prop) :=
  ∀ f, Linear op f → ∃ g : E → K,
    (∀ x, g x * (1 + f x*f x) = 1) ∧ Jet g (fun _ => 0)
theorem exists_half : ∃ u : K, u+u = 1 := by
  have d : (1 : K)+1 ≠ 0 := fun h => o_ne (two _ h)
  obtain ⟨u,h⟩ := solve _ 1 d
  rw [mad,mro] at h
  exact ⟨u,h⟩
omit [Zero E] in
theorem linearScale (a : K) {f : E → K} (hf : Linear op f) :
    Linear op (fun x => a*f x) := by
  intro x c y
  dsimp only
  rw [hf,mad,mul_swap a c]
theorem linearZero (h0 : op 0 1 0 = 0) {f : E → K} (hf : Linear op f) : f 0 = 0 := by
  have h := hf 0 1 0
  rw [h0,mlo] at h
  exact add_cancel _ _ 0 (h.symm.trans (arz _).symm)
theorem jet_neg (laws : JetLaws Jet) {f df : E → K} (hf : Jet f df) :
    Jet (fun x => -f x) (fun x => -df x) := by
  have h := laws.mul (laws.const (-1)) hf
  simp only [mlz,mnl,mlo,alz] at h
  exact h
theorem circle (u g : K) (hg : g*(1+u*u) = 1) :
    (g*(1 + -(u*u)))*(g*(1 + -(u*u))) + (g*(u+u))*(g*(u+u)) = 1 := by
  have pair (x : K) : (g*x)*(g*x) = g*g*(x*x) := by
    rw [mas g x,mul_swap x g,mas g g]
  have ident : (1 + -(u*u))*(1 + -(u*u)) + (u+u)*(u+u) = (1+u*u)*(1+u*u) := by
    let t := u*u
    have dis (a : K) : (1+a)*(1+a) = (1+a)+(a+a*a) := by rw [mac,mlo,mad,mro]
    rw [dis,dis,mac u u,mad u u,mnl,mnr,nn,exchange]
    have restore : -t + (t+t) = t := by rw [←aas,ali,alz]
    change ((1 + -t) + (t+t)) + ((-t + t*t)+(t+t)) = (1+t)+(t+t*t)
    rw [aas 1,restore, acm (-t) (t*t), aas (t*t),restore,acm (t*t)]
  rw [pair,pair,←mad,ident,←pair,hg,mro]
theorem scalarRotation (laws : JetLaws Jet) (h0 : op 0 1 0 = 0)
    (lin : ∀ f, Linear op f → Jet f f) (inv : Reciprocal op Jet)
    (f : E → K) (hf : Linear op f) :
    ∃ c s : E → K, c 0 = 1 ∧ s 0 = 0 ∧
      (∀ x, c x*c x+s x*s x = 1) ∧ Jet c (fun _ => 0) ∧ Jet s f := by
  obtain ⟨a,ha⟩ := exists_half (K := K)
  let u := fun x => a*f x
  have hu : Linear op u := linearScale a hf
  have u0 := linearZero h0 hu
  obtain ⟨g,hg,jg⟩ := inv u hu
  have g0 : g 0 = 1 := by simpa only [u0,mrz,arz,mro] using hg 0
  have tw (x) : u x + u x = f x := by
    dsimp only [u]
    rw [←mac,ha,mlo]
  refine ⟨fun x => g x*(1 + -(u x*u x)),fun x => g x*(u x+u x),
    by simp only [g0,u0,mrz,nz,arz,mro],
    by simp only [g0,u0,arz,mrz],fun x => circle _ _ (hg x),?_,?_⟩
  · have h := laws.mul jg (laws.add (laws.const 1) (jet_neg laws (laws.mul (lin u hu) (lin u hu))))
    simp only [u0,g0,mrz,mlz,arz,nz] at h
    exact h
  · have h := laws.mul jg (laws.add (lin u hu) (lin u hu))
    have he : (fun x => u x+u x) = f := funext tw
    simp only [g0,mlz,alz,mlo] at h
    rw [he] at h
    exact h
end Augment.Plane
end
section
namespace NG.Finite
open Augment Augment.Scalar NG.Release NG.Local
variable {J : Type} [DecidableEq J] (l : List J) (H : J → J → Prop)
def Cell := {p : J × J // l.idxOf p.1 < l.idxOf p.2 ∧ ¬ H p.1 p.2}
def fst (e : Cell l H) := e.val.1
def snd (e : Cell l H) := e.val.2
variable {l H}
theorem cell_ne (e : Cell l H) : fst l H e ≠ snd l H e := by
  intro eq
  have h : l.idxOf (fst l H e) < l.idxOf (snd l H e) := e.property.1
  rw [eq] at h
  exact Nat.lt_irrefl _ h
def Matches (e : Cell l H) (i j : J) :=
  (i = fst l H e ∧ j = snd l H e) ∨ (i = snd l H e ∧ j = fst l H e)
theorem same {e a : Cell l H} (h : Matches e (fst l H a) (snd l H a)) : a = e := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact Subtype.ext (Prod.ext u v)
  have ae : l.idxOf (fst l H a) < l.idxOf (snd l H a) := a.property.1
  rw [u,v] at ae
  exact False.elim (Nat.lt_asymm e.property.1 ae)
theorem available (full : ∀ i, i ∈ l) (sy : ∀ i j, H i j → H j i)
    {i j} (ne : i ≠ j) (miss : ¬ H i j) : ∃ e : Cell l H, Matches e i j := by
  rcases Nat.lt_trichotomy (l.idxOf i) (l.idxOf j) with h|h|h
  · exact ⟨⟨(i,j),h,miss⟩,Or.inl ⟨rfl,rfl⟩⟩
  · have ei := List.getElem_idxOf (List.idxOf_lt_length_of_mem (full i))
    have ej := List.getElem_idxOf (List.idxOf_lt_length_of_mem (full j))
    have eq := congrArg (fun k => l[k]?) h
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (full i)),List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (full j)),ei,ej] at eq
    exact False.elim (ne (Option.some.inj eq))
  · exact ⟨⟨(j,i),h,fun a => miss (sy j i a)⟩,Or.inr ⟨rfl,rfl⟩⟩
theorem enum (full : ∀ i, i ∈ l) (H : J → J → Prop) :
    ∃ s : List (Cell l H), ∀ e, e ∈ s := by
  classical
  let f : J × J → Option (Cell l H) := fun p =>
    if hp : l.idxOf p.1 < l.idxOf p.2 ∧ ¬ H p.1 p.2 then some ⟨p,hp⟩ else none
  refine ⟨(allPairs l).filterMap f, ?_⟩
  intro e
  apply List.mem_filterMap.mpr
  exact ⟨e.val,allPairs_full l full _ _,by dsimp only [f]; rw [dif_pos e.property]; rfl⟩
variable {K : Type} [Zero K]
noncomputable def put (x : Cell l H → K) (i j : J) : K := by
  classical
  exact if h : ∃ e : Cell l H, Matches e i j then x h.choose else 0
def read (l : List J) (H : J → J → Prop) (A : Mat J K) (e : Cell l H) :=
  A (fst l H e) (snd l H e)
theorem atCell (x : Cell l H → K) (e : Cell l H) :
    put x (fst l H e) (snd l H e) = x e := by
  have h : ∃ a : Cell l H, Matches a (fst l H e) (snd l H e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  unfold put
  rw [dif_pos h,← same h.choose_spec]
theorem put_sym (x : Cell l H → K) : GraphSym (put x) := by
  intro i j
  have flip (u v : J) (e : Cell l H) (h : Matches e u v) : Matches e v u :=
    h.elim (fun s => Or.inr ⟨s.2,s.1⟩) (fun s => Or.inl ⟨s.2,s.1⟩)
  have unique {u v} (e a : Cell l H) (h : Matches e u v) (g : Matches a u v) : e = a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same g
    · exact same (flip _ _ _ g)
  unfold put
  split <;> rename_i h <;> split <;> rename_i q
  · exact congrArg x (unique _ _ h.choose_spec (flip _ _ _ q.choose_spec))
  · exact False.elim (q ⟨_,flip _ _ _ h.choose_spec⟩)
  · exact False.elim (h ⟨_,flip _ _ _ q.choose_spec⟩)
  · rfl
theorem atMatch (x : Cell l H → K) {e : Cell l H} {i j} (h : Matches e i j) :
    put x i j = x e := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact atCell x e
  · exact (put_sym x _ _).trans (atCell x e)
variable [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def op {I : Type} (x : I → K) (c : K) (y : I → K) : I → K := fun i => x i + c * y i
theorem put_mix (x : Cell l H → K) (c : K) (y : Cell l H → K) :
    put (op x c y) = matrixMix (put x) c (put y) := by
  funext i j
  unfold matrixMix put
  split
  · rfl
  · rw [mrz,arz]
local instance zfun {I : Type} : Zero (I → K) := ⟨fun _ => 0⟩
local instance afun {I : Type} : Add (I → K) := ⟨fun x y i => x i + y i⟩
local instance nfun {I : Type} : Neg (I → K) := ⟨fun x i => -(x i)⟩
variable (K) (R : Type) [Zero R] [Add R] [LE R]
structure Euclidean (I : Type) where
  n : (I → K) → R
  order : Radii R
  norm : NormLaws n
  N : ((I → K) → Prop) → Prop
  C : ((I → K) → K) → Prop
  nh : NearLaws 0 N C
  axis : ∀ r, ¬r ≤ 0 → ∀ i : I, ∃ t, n t + n t ≤ r ∧ t i ≠ 0 ∧ ∀ j, t j ≠ 0 → j = i
  jet : ((I → K) → K) → ((I → K) → K) → Prop
  laws : JetLaws jet
  lin : ∀ f, Linear op f → jet f f
  cont : ∀ f g, jet f g → C f
  reciprocal : Plane.Reciprocal op jet
  approx : ∀ B D : (I → K) → (I → K), (∀ i, jet (fun x => B x i) (fun x => D x i)) →
    ∀ p, N p → ∃ r : R, ¬r ≤ 0 ∧ (∀ x, n x ≤ r → p x) ∧
      ∀ x h, n x ≤ r → n (x+h) ≤ r →
        let z := n (B (x+h) + -(B x + D h))
        z + z + z ≤ n h
  extreme : ∀ B : (I → K) → (I → K), (∀ i, C (fun x => B x i)) →
    ∀ r, ¬r ≤ 0 → Extreme n B r
end NG.Finite
end
section
namespace Augment.Plane
open Scalar
variable {J K : Type} [DecidableEq J]
variable [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
omit [DecidableEq J] in
private theorem transpose_mm (l : List J) (A B : Mat J K) :
    transposeM (mm l A B) = mm l (transposeM B) (transposeM A) := by
  funext i j
  exact total_eq l (fun _ _ => mcm _ _)
theorem orthogonal_mul (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    {A B : Mat J K} (ha : Orthogonal l A) (hb : Orthogonal l B) :
    Orthogonal l (mm l A B) := by
  constructor
  · rw [transpose_mm,mm_assoc,←mm_assoc l (transposeM A),ha.1,jet_id_left l nd full,hb.1]
    rfl
  · rw [transpose_mm,mm_assoc,←mm_assoc l B,hb.2,jet_id_left l nd full,ha.2]
    rfl
def pick (a i : J) (c : K) := if i = a then c else 0
def rotate (a b : J) (c s : K) : Mat J K := fun i j =>
  if i = a then pick a j c + pick b j s
  else if i = b then pick a j (-s) + pick b j c
  else pick i j 1
theorem rotate_transpose (a b : J) (ne : a ≠ b) (c s : K) :
    transposeM (rotate a b c s) = rotate a b c (-s) := by
  funext i j
  by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases ja : j = a <;> by_cases jb : j = b
  all_goals try exact False.elim (ne (ia.symm.trans ib))
  all_goals try exact False.elim (ne (ja.symm.trans jb))
  all_goals try subst i
  all_goals try subst j
  all_goals simp_all [transposeM,rotate,pick,arz,alz,nn,Ne.symm ne]
  all_goals try (intro e; cases e; contradiction)
  all_goals simp [eq_comm]
theorem rotate_zero (l : List J) (X : Mat J K) (a b : J) :
    rotate a b 1 0 = mpow l X 0 := by
  funext i j
  by_cases ia : i = a
  · subst i
    simp [rotate,pick,mpow,eq_comm,arz]
  by_cases ib : i = b
  · subst i
    simp [rotate,pick,mpow,ia,eq_comm,alz,nz]
  simp [rotate,pick,mpow,ia,ib,eq_comm]
theorem rotate_left (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : J) (c s : K) (X : Mat J K) (i j : J) :
    mm l (rotate a b c s) X i j =
    if i = a then c * X a j + s * X b j
    else if i = b then (-s)*X a j + c * X b j
    else X i j := by
  have h (u : J) (v : K) :
      total l (fun r => pick u r v * X r j) = v * X u j := by
    rw [total_single l nd _ u (full u)]
    · simp [pick]
    · intro k _ nk
      simp [pick,nk,mlz]
  unfold mm rotate
  split
  · simp only [mac,total_add,h]
  · split
    · simp only [mac,total_add,h]
    · simp only [h,mlo]
theorem rotate_right_inverse (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : J) (ne : a ≠ b) (c s : K) (unit : c*c + s*s = 1) :
    mm l (rotate a b c s) (rotate a b c (-s)) = mpow l (rotate a b c s) 0 := by
  funext i j
  rw [rotate_left l nd full]
  have e : c * -s + s*c = 0 := by rw [mnr,mcm s c,ali]
  have f : -s*c + c*s = 0 := by rw [mnl,mcm s c,ali]
  have g : -s * -s + c*c = 1 := by rw [mnl,mnr,nn,acm]; exact unit
  by_cases ia : i = a
  · subst i
    by_cases ja : j = a
    · subst j
      simp [rotate,pick,mpow,ne,Ne.symm ne,arz,nn,unit]
    by_cases jb : j = b
    · subst j
      simp [rotate,pick,mpow,ne,Ne.symm ne,alz,e]
    simp [rotate,pick,mpow,Ne.symm ne,ja,jb,Ne.symm ja,arz,mrz]
  by_cases ib : i = b
  · subst i
    by_cases ja : j = a
    · subst j
      simp [rotate,pick,mpow,ne,Ne.symm ne,arz,nn,f]
    by_cases jb : j = b
    · subst j
      simp [rotate,pick,mpow,Ne.symm ne,alz,g]
    simp [rotate,pick,mpow,Ne.symm ne,ja,jb,Ne.symm jb,arz,mrz]
  simp [rotate,pick,mpow,ia,ib,eq_comm]
theorem orthogonal_rotate (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : J) (ne : a ≠ b) (c s : K) (unit : c*c + s*s = 1) :
    Orthogonal l (rotate a b c s) := by
  unfold Orthogonal
  rw [rotate_transpose a b ne]
  refine ⟨?_,rotate_right_inverse l nd full a b ne c s unit⟩
  have h := rotate_right_inverse l nd full a b ne c (-s)
    (by rw [mnl,mnr,nn]; exact unit)
  rw [nn] at h
  exact h
end Augment.Plane
end
section
namespace Augment.Plane
open Scalar
variable {E J K : Type} [DecidableEq J]
variable [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {Jet : (E → K) → (E → K) → Prop} {op : E → K → E → E}
def Tangent (l : List J) (Jet : (E → K) → (E → K) → Prop)
    (A : E → Mat J K) : Prop :=
  ∃ Q : E → Mat J K, (∀ x, Orthogonal l (Q x)) ∧
    (∀ X : Mat J K, Q 0 = mpow l X 0) ∧
    ∀ i j, Jet (fun x => Q x i j) (fun x => A x i j)
variable (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
include nd full
theorem tangent_zero (laws : JetLaws Jet) :
    Tangent l Jet (fun _ _ _ => 0) :=
  let Z : Mat J K := fun _ _ => 0
  ⟨fun _ => mpow l Z 0,fun _ => orthogonal_identity l nd full Z,fun _ => rfl,
    fun i j => laws.const (mpow l Z 0 i j)⟩
theorem tangent_add (laws : JetLaws Jet) {A B : E → Mat J K}
    (ha : Tangent l Jet A) (hb : Tangent l Jet B) :
    Tangent l Jet (fun x => addM (A x) (B x)) := by
  obtain ⟨P,hP,pzero,dp⟩ := ha
  obtain ⟨Q,hQ,qzero,dq⟩ := hb
  refine ⟨fun x => mm l (P x) (Q x), fun x => orthogonal_mul l nd full (hP x) (hQ x),?_,?_⟩
  · intro X
    dsimp only
    rw [pzero X,jet_id_left l nd full,qzero X]
  · intro i j
    have h := jet_mm laws l P A Q B dp dq i j
    simp only [pzero (A 0),qzero (A 0),jet_id_left (K := K) l nd full,jet_id_right (K := K) l nd full] at h
    exact h
theorem tangent_sum {I : Type} (laws : JetLaws Jet) (s : List I)
    (A : I → E → Mat J K) (h : ∀ i, Tangent l Jet (A i)) :
    Tangent l Jet (fun x a b => total s (fun i => A i x a b)) := by
  induction s with
  | nil => exact tangent_zero l nd full laws
  | cons i s ih =>
    exact tangent_add l nd full laws (h i) ih
omit nd full in
theorem planeJet (laws : JetLaws Jet) {c s f : E → K}
    (jc : Jet c (fun _ => 0)) (js : Jet s f) (a b : J) (ne : a ≠ b)
    (i j : J) : Jet (fun x => rotate a b (c x) (s x) i j)
      (fun x => f x * skewSingle a b i j) := by
  have jn := jet_neg laws js
  have zn := laws.const 0
  have on := laws.const 1
  by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases ja : j = a <;> by_cases jb : j = b
  all_goals try exact False.elim (ne (ia.symm.trans ib))
  all_goals try exact False.elim (ne (ja.symm.trans jb))
  all_goals try subst i
  all_goals try subst j
  all_goals simp_all [rotate,pick,skewSingle,single,addM,negM,Ne.symm ne,
    arz,alz,mrz,mro,mnr,nz]
  all_goals first | exact jc | exact js | exact jn | exact laws.const _
theorem tangent_plane (laws : JetLaws Jet) (h0 : op 0 1 0 = 0)
    (lin : ∀ f, Linear op f → Jet f f) (inv : Reciprocal op Jet)
    (a b : J) (f : E → K) (hf : Linear op f) :
    Tangent l Jet (fun x i j => f x * skewSingle a b i j) := by
  by_cases ne : a = b
  · subst b
    have h : (fun x i j => f x * skewSingle a a i j) = (fun _ _ _ => 0) := by
      funext x i j
      rw [skewSingle,addM,negM,ari,mrz]
    rw [h]
    exact tangent_zero _ nd full laws
  obtain ⟨c,s,c0,s0,unit,jc,js⟩ := scalarRotation laws h0 lin inv f hf
  refine ⟨fun x => rotate a b (c x) (s x),
    fun x => orthogonal_rotate l nd full a b ne _ _ (unit x),?_,
    planeJet laws jc js a b ne⟩
  intro X
  dsimp only
  rw [c0,s0]
  exact rotate_zero _ _ _ _
end Augment.Plane
end
section
namespace Augment.Plane
open Scalar
variable {E J K : Type} [DecidableEq J]
variable [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem entry_sum (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat J K) (i j : J) :
    total l (fun a => total l (fun b => A a b * single a b i j)) = A i j := by
  rw [total_single l nd _ i (full i)]
  · rw [total_single l nd _ j (full j)]
    · simp [single,mro]
    · intro k _ ne
      simp [single,Ne.symm ne,mrz]
  · intro k _ ne
    apply total_zero
    intro t _
    simp [single,Ne.symm ne,mrz]
theorem skew_sum (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (u : K) (hu : u+u = 1) (A : Mat J K) (ha : Skew A) (i j : J) :
    total l (fun a => total l (fun b => (u * A a b)*skewSingle a b i j)) =
      A i j := by
  let M : Mat J K := fun a b => u * A a b
  have split (a b : J) : (u * A a b)*skewSingle a b i j =
      M a b * single a b i j + -(M a b * single a b j i) := by
    unfold skewSingle addM negM
    rw [mad,mnr,transpose_single b a]
  simp only [split,total_add,total_neg,entry_sum (K := K) l nd full]
  change u * A i j + -(u * A j i) = A i j
  rw [ha j i,mnr,nn,←mac,hu,mlo]
theorem planeRotation (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    {Jet : (E → K) → (E → K) → Prop} {op : E → K → E → E}
    (laws : JetLaws Jet) (h0 : op 0 1 0 = 0)
    (lin : ∀ f, Linear op f → Jet f f) (inv : Reciprocal op Jet)
    (A : E → {M : Mat J K // Skew M})
    (ha : ∀ i j, Linear op (fun x => (A x).val i j)) :
    Tangent l Jet (fun x => (A x).val) := by
  obtain ⟨u,hu⟩ := exists_half (K := K)
  let F := fun a b x i j => (u * (A x).val a b) * skewSingle a b i j
  have h (a b : J) : Tangent l Jet (F a b) :=
    tangent_plane l nd full laws h0 lin inv a b _ (linearScale _ (ha a b))
  have line (a : J) :
      Tangent l Jet (fun x i j => total l (fun b => F a b x i j)) :=
    tangent_sum l nd full laws l (F a) (h a)
  have rep : (fun x => (A x).val) =
      (fun x i j => total l (fun a => total l (fun b => F a b x i j))) :=
    funext fun x => funext fun i => funext fun j =>
      (skew_sum l nd full u hu (A x).val (A x).property i j).symm
  rw [rep]
  exact tangent_sum l nd full laws l (fun a x i j => total l (fun b => F a b x i j)) line
end Augment.Plane
end
section
namespace NG.Finite
open Augment Augment.Scalar NG.Release NG.Local
local instance useZero {I K : Type} [Zero K] : Zero (I → K) := zfun
local instance useAdd {I K : Type} [Add K] : Add (I → K) := afun
local instance useNeg {I K : Type} [Neg K] : Neg (I → K) := nfun
variable {K R J : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
    [Zero R] [Add R] [LE R] [DecidableEq J]
theorem coordinate (setup : ∀ I : Type, (∃ l : List I, ∀ i, i ∈ l) →
    Nonempty (Euclidean K R I)) (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l) :
    Coordinates l K := by
  intro H sy
  obtain ⟨U⟩ := setup (Cell l H) (enum full H)
  have h0 : op (0 : Cell l H → K) 1 0 = 0 := by
    funext i
    change 0 + 1 * (0:K) = 0
    rw [mrz,arz]
  refine ⟨Cell l H → K,R,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,⟨{
      n := U.n, order := U.order, norm := U.norm, N := U.N, C := U.C, nh := U.nh
      put := put, sym := put_sym, read := read l H
      readZero := ?_, proj := ?_, coord := ?_, axis := ?_
      op := op, origin := h0, section_lin := put_mix
      Jet := U.jet, laws := U.laws, lin := U.lin, continuous := U.cont
      planeRotation := Plane.planeRotation l nd full U.laws h0 U.lin U.reciprocal
      approximation := fun B D d => U.approx (fun x => read l H (B x)) (fun h => read l H (D h))
        (fun e => d (fst l H e) (snd l H e))
      extreme := fun B D d => U.extreme (fun x => read l H (B x))
        (fun e => U.cont _ _ (d (fst l H e) (snd l H e))) }⟩⟩
  · intro M blank
    funext e
    exact blank _ _ (cell_ne e) e.property.2
  · intro M t eq
    funext e
    exact (eq _ _ (cell_ne e) e.property.2).trans (atCell t e)
  · intro M t sym mt i j ne miss
    obtain ⟨e,he⟩ := available full sy ne miss
    rw [atMatch t he,←mt]
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact sym _ _
  · intro r pos i j ne miss
    obtain ⟨e,he⟩ := available full sy ne miss
    obtain ⟨t,le,nz,only⟩ := U.axis r pos e
    refine ⟨t,le,by rw [atMatch t he]; exact nz,?_⟩
    intro a b ab no val
    obtain ⟨d,hd⟩ := available full sy ab no
    rw [atMatch t hd] at val
    have eq := only d val
    subst d
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
end NG.Finite
end
section
namespace SixBase.Active
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K)
variable {n : Nat}
def nth : Nat → Ix
  | 0 => .a
  | 1 => .b
  | 2 => .c
  | 3 => .d
  | 4 => .e
  | _ => .f
def label (i : Fin n) := nth i.val
theorem numbered (h : n ≤ 6) (i : Fin n) : num (label i) = i.val := by
  unfold label
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases this with e|e|e|e|e|e <;> rw [e] <;> rfl
theorem label_inj (h : n ≤ 6) (i j : Fin n) (e : label i = label j) : i = j := by
  apply Fin.ext
  rw [← numbered h i, ← numbered h j, e]
theorem invert (i : Ix) (hi : num i < n) : label (⟨num i,hi⟩ : Fin n) = i := by
  cases i <;> rfl
def paddedVec (f : Fin n → K) (i : Ix) := if h : num i < n then f ⟨num i,h⟩ else 0
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [Sub K] in
theorem at_label (h : n ≤ 6) (f : Fin n → K) (i : Fin n) :
    paddedVec f (label i) = f i := by
  have ok := numbered h i
  unfold paddedVec
  rw [dif_pos (show num (label i) < n from by omega)]
  exact congrArg f (Fin.ext ok)
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [Sub K] in
theorem past (f : Fin n → K) (i : Ix) (h : n ≤ num i) : paddedVec f i = 0 :=
  dif_neg (Nat.not_lt.mpr h)
omit [Sub K] in
theorem summation (h : 1 ≤ n ∧ n ≤ 6) (f : Ix → K)
    (pad : ∀ i, n ≤ num i → f i = 0) :
    totalOn f vertices = Augment.total (List.finRange n) (fun i => f (label i)) := by
  have alt : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  simp only [vertices,totalOn]
  rcases alt with e|e|e|e|e|e <;> subst n
  · rw [pad .b (by decide),pad .c (by decide),pad .d (by decide),pad .e (by decide),
      pad .f (by decide),arz,arz,arz,arz,arz]
    rfl
  · rw [pad .c (by decide),pad .d (by decide),pad .e (by decide),pad .f (by decide),arz,arz,arz,arz]
    rfl
  · rw [pad .d (by decide),pad .e (by decide),pad .f (by decide),arz,arz,arz]
    rfl
  · rw [pad .e (by decide),pad .f (by decide),arz,arz]
    rfl
  · rw [pad .f (by decide),arz]
    rfl
  · rfl
theorem cast_zero : D.cast 0 = 0 := by
  have h := D.scale_as_mul 0 1
  rw [D.zero_scale, mro] at h
  exact h.symm
theorem cast_ne {a : Int} (ha : a ≠ 0) : D.cast a ≠ 0 := by
  intro no
  apply o_ne (K := K)
  apply D.cancel a 1 ha
  rw [D.scale_as_mul, no, mlz]
def block (n : Nat) (A : SixBase.Mat) : Augment.Mat (Fin n) K :=
  fun i j => D.cast (A (label i) (label j))
omit [One K] [Neg K] [Scalar K] in
theorem block_sym (A : SixBase.Mat) (sy : ∀ i j, A i j = A j i) :
    Augment.GraphSym (block D n A) := fun i j => congrArg D.cast (sy (label i) (label j))
theorem cast_prod (hn : 1 ≤ n ∧ n ≤ 6) (A : SixBase.Mat)
    (pad : ∀ i j, n ≤ num j → A i j = 0) (i j : Fin n) :
    D.cast (prod A A (label i) (label j)) =
    mm (List.finRange n) (block D n A) (block D n A) i j := by
  have h := prod_scale D.toScalars A A (label i) (label j) 1
  rw [D.scale_as_mul, mro, summation hn _ (by
      intro x hx
      rw [pad _ _ hx, D.zero_scale])] at h
  refine h.trans ?_
  apply total_eq
  intro x _
  rw [D.scale_as_mul, D.scale_as_mul, mro]
  rfl
end SixBase.Active
end
section
namespace SixBase.Active
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K) {n : Nat}
section
omit [One K] [Add K] [Mul K] [Neg K] [Scalar K] [Sub K]
def extend (X : Augment.Mat (Fin n) K) : Pair → K :=
  fun p => paddedVec (fun i => paddedVec (X i) p.2) p.1
theorem extend_row (X : Augment.Mat (Fin n) K) (i j : Ix) (h : n ≤ num i) :
    extend X (i,j) = 0 := past _ _ h
theorem extend_col (X : Augment.Mat (Fin n) K) (i j : Ix) (h : n ≤ num j) :
    extend X (i,j) = 0 := by
  change paddedVec (fun a => paddedVec (X a) j) i = 0
  unfold paddedVec
  split
  · exact dif_neg (Nat.not_lt.mpr h)
  · rfl
theorem extend_at (h : n ≤ 6) (X : Augment.Mat (Fin n) K) (i j : Fin n) :
    extend X (label i,label j) = X i j := by
  change paddedVec (fun a => paddedVec (X a) (label j)) (label i) = X i j
  rw [at_label h, at_label h]
theorem extend_sym (hn : n ≤ 6) (X : Augment.Mat (Fin n) K) (sy : Augment.GraphSym X) (i j : Ix) :
    extend X (i,j) = extend X (j,i) := by
  by_cases hi : n ≤ num i
  · rw [extend_row X _ _ hi, extend_col X _ _ hi]
  by_cases hj : n ≤ num j
  · rw [extend_col X _ _ hj, extend_row X _ _ hj]
  rw [← invert i (Nat.lt_of_not_ge hi),← invert j (Nat.lt_of_not_ge hj),
    extend_at hn,extend_at hn, sy]
theorem extend_diag (hn : n ≤ 6) (X : Augment.Mat (Fin n) K) (diag : ∀ i, X i i = 0) (i : Ix) :
    extend X (i,i) = 0 := by
  by_cases hi : n ≤ num i
  · exact extend_row X i i hi
  rw [← invert i (Nat.lt_of_not_ge hi), extend_at hn, diag]
end
theorem left_at (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (i j : Fin n) :
    leftProduct D.toScalars A (extend X) (label i) (label j) =
      mm (List.finRange n) (block D n A) X i j := by
  unfold leftProduct
  rw [summation hn _ (by intro k h; rw [extend_row X _ _ h,D.scale_zero])]
  apply total_eq
  intro k _
  rw [extend_at hn.2,D.scale_as_mul]
  rfl
theorem right_at (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (i j : Fin n) :
    rightProduct D.toScalars (extend X) A (label i) (label j) =
      mm (List.finRange n) X (block D n A) i j := by
  unfold rightProduct
  rw [summation hn _ (by intro k h; rw [extend_col X _ _ h,D.scale_zero])]
  apply total_eq
  intro k _
  rw [extend_at hn.2,D.scale_as_mul,mcm]
  rfl
theorem comm_transport (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (sy : ∀ i j, A i j = A j i) (pad : ∀ i j, n ≤ num j → A i j = 0)
    (hc : Comm (List.finRange n) (block D n A) X) (i j : Ix) :
    leftProduct D.toScalars A (extend X) i j =
      rightProduct D.toScalars (extend X) A i j := by
  by_cases hi : n ≤ num i
  · have x : leftProduct D.toScalars A (extend X) i j = 0 := by
      apply totalOn_zero D.toScalars
      intro k _
      rw [sy i k,pad _ _ hi,D.zero_scale]
    rw [x]
    symm
    apply totalOn_zero D.toScalars
    intro k _
    rw [extend_row X _ _ hi,D.scale_zero]
  by_cases hj : n ≤ num j
  · have x : leftProduct D.toScalars A (extend X) i j = 0 := by
      apply totalOn_zero D.toScalars
      intro k _
      rw [extend_col X _ _ hj,D.scale_zero]
    rw [x]
    symm
    apply totalOn_zero D.toScalars
    intro k _
    rw [pad _ _ hj,D.zero_scale]
  rw [← invert i (Nat.lt_of_not_ge hi),← invert j (Nat.lt_of_not_ge hj),
    left_at D hn, right_at D hn,hc]
omit [Sub K] in
theorem power_one (X : Augment.Mat (Fin n) K) :
    mpow (List.finRange n) X 1 = X := by
  funext i j
  change Augment.total (List.finRange n) (fun k => X i k * (if k = j then 1 else 0)) = X i j
  rw [total_single _ (List.nodup_finRange n) _ j (List.mem_finRange j)
    (by intro k _ e; rw [if_neg e, mrz]),if_pos rfl,mro]
theorem trace_transport (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (pad : ∀ i j, n ≤ num j → A i j = 0) :
    traceRight D.toScalars (extend X) (prod A A) =
    trm (List.finRange n) X (mpow (List.finRange n) (block D n A) 2) := by
  have h : block D n (prod A A) = mm (List.finRange n) (block D n A) (block D n A) :=
    funext fun i => funext fun j => cast_prod D hn A pad i j
  unfold traceRight
  rw [summation hn _ (by
      intro i hi
      apply totalOn_zero D.toScalars
      intro k _
      rw [extend_row X _ _ hi,D.scale_zero])]
  apply total_eq
  intro i _
  rw [right_at D hn, h]
  change _ = mm _ X (mm _ _ (mpow (List.finRange n) (block D n A) 1)) i i
  rw [power_one]
theorem active_smp (bg : Background K) (hn : 1 ≤ n ∧ n ≤ 6)
    (A : SixBase.Mat) (sy : ∀ i j, A i j = A j i)
    (pad : ∀ i j, n ≤ num j → A i j = 0) (hs : SmallSMP D.toScalars A n) :
    SMP (List.finRange n) (block D n A) := by
  intro X sym pat comm tr
  have cover := bg.spectral (List.finRange n) (List.nodup_finRange n) (fun i => List.mem_finRange i)
  have t := (all_trace_iff _ (List.nodup_finRange n) (fun i => List.mem_finRange i)
    cover _ X (block_sym D A sy)).mp tr 2
  have zero : ∀ p, extend X p = 0 := by
    refine hs (extend X) (extend_sym hn.2 X sym) (extend_diag hn.2 X pat.1)
      (extend_col X) ?_ (comm_transport D hn X A sy pad comm) ?_
    · intro i j nz
      by_cases hi : n ≤ num i
      · exact extend_row X i j hi
      by_cases hj : n ≤ num j
      · exact extend_col X i j hj
      let a : Fin n := ⟨num i,Nat.lt_of_not_ge hi⟩
      let b : Fin n := ⟨num j,Nat.lt_of_not_ge hj⟩
      have ia : label a = i := invert i _
      have jb : label b = j := invert j _
      rw [←ia,←jb,extend_at hn.2]
      by_cases ab : a = b
      · rw [ab,pat.1]
      apply pat.2 _ _ ⟨ab,?_⟩
      unfold block
      rw [ia,jb]
      exact cast_ne D nz
    · rw [trace_transport D hn X A pad,t]
  intro i j
  exact (extend_at hn.2 X i j).symm.trans (zero _)
end SixBase.Active
end
section
namespace SixBase.Active
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K) {n : Nat}
theorem active_root (hn : 1 ≤ n ∧ n ≤ 6) (A : SixBase.Mat)
    (sy : ∀ i j, A i j = A j i) (pad : ∀ i j, n ≤ num j → A i j = 0)
    (r : K) (hr : Root (List.finRange n) (block D n A) r) : SixBase.Eigen D A n r := by
  obtain ⟨x,hx,i,hi⟩ := hr
  refine ⟨paddedVec x,⟨label i,by rw [at_label hn.2]; exact hi⟩,past x,?_⟩
  intro j
  by_cases hj : n ≤ num j
  · rw [past x _ hj,mrz]
    apply totalOn_zero D.toScalars
    intro k _
    rw [sy j k,pad _ _ hj,D.zero_scale]
  · rw [← invert j (Nat.lt_of_not_ge hj),at_label hn.2,← hx]
    unfold act
    rw [summation hn _ (by intro k h; rw [past x k h,D.scale_zero])]
    apply total_eq
    intro k _
    rw [at_label hn.2,D.scale_as_mul]
    rfl
theorem active_few (bg : Background K) (hn : 1 ≤ n ∧ n ≤ 6) (A : SixBase.Mat)
    (sy : ∀ i j, A i j = A j i) (pad : ∀ i j, n ≤ num j → A i j = 0)
    (d : Nat) (h : Few D A n d) : rootNumber (List.finRange n) (block D n A) ≤ d := by
  let l := List.finRange n
  have nd : l.Nodup := List.nodup_finRange _
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  have pos := positive_of_cover l (bg.spectral l nd full)
  let m := rootNumber l (block D n A)
  obtain ⟨ev,dis,spec⟩ := counts_rootNumber l nd full pos (block D n A) (block_sym D A sy)
  let f := fun i : Fin m => ev i.val
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j e
    apply Fin.ext
    exact Classical.byContradiction (fun ne => dis i.val i.isLt j.val j.isLt ne e)
  have aux (xs : List (Fin m)) (nx : xs.Nodup) : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp nx
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nt⟩
      intro he
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
      exact na (inj b a eq ▸ hb)
  have b := h _ (aux _ (List.nodup_finRange m)) (by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact active_root D hn A sy pad _ ((spec _).mpr ⟨i.val,i.isLt,rfl⟩))
  simpa only [List.length_map,List.length_finRange] using b
end SixBase.Active
end
section
namespace SixBase
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Augment.Scalar K]
namespace SpectralCast
def natVal : Nat → K
  | 0 => 0
  | n+1 => 1 + natVal n
def intVal : Int → K
  | .ofNat n => natVal n
  | .negSucc n => -(natVal (n+1))
theorem natVal_total {I : Type} (l : List I) :
    Augment.total l (fun _ => (1 : K) * 1) = natVal l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1 * 1 + Augment.total l (fun _ => (1 : K) * 1) = (1 : K) + natVal l.length
    rw [ih,mro]
theorem natVal_ne (bg : Background K) (n : Nat) (hn : 0 < n) :
    (natVal n : K) ≠ 0 := by
  have pos := positive_of_cover (List.finRange n)
    (bg.spectral _ (List.nodup_finRange _) (fun i => List.mem_finRange i))
  have h := pos (fun _ => (1 : K)) ⟨⟨0,hn⟩,o_ne⟩
  rw [natVal_total, List.length_finRange] at h
  exact h
theorem intVal_ne (bg : Background K) (z : Int) (h : z ≠ 0) : (intVal z : K) ≠ 0 := by
  cases z with
  | ofNat n => exact natVal_ne bg n (Nat.pos_of_ne_zero (fun e => h (congrArg Int.ofNat e)))
  | negSucc n =>
    intro e
    have a := congrArg (fun x : K => -x) e
    change -(-(natVal (n+1) : K)) = -0 at a
    rw [nn, nz] at a
    exact natVal_ne bg (n+1) (by omega) a
theorem intVal_succ (z : Int) : (intVal (z+1) : K) = 1 + intVal z := by
  cases z with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) from rfl]
    rfl
  | negSucc n =>
    have e : (intVal (Int.negSucc n + 1) : K) = -(natVal n) := by
      cases n with
      | zero =>
        rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by decide, intVal, natVal, nz]
      | succ m =>
        rw [show Int.negSucc (m+1) + 1 = Int.negSucc m by omega]
        rfl
    rw [e, intVal, natVal, nadd, ← aas, ari, alz]
private theorem int_rec (P : Int → Prop) (base : P 0)
    (step : ∀ z, P z ↔ P (z+1)) (z : Int) : P z := by
  cases z with
  | ofNat n =>
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n + 1 from rfl]
      exact (step _).mp ih
  | negSucc n =>
    induction n with
    | zero =>
      apply (step _).mpr
      rw [show Int.negSucc 0 + 1 = 0 by decide]
      exact base
    | succ n ih =>
      apply (step _).mpr
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      exact ih
theorem intVal_add (a b : Int) : (intVal (a+b) : K) = intVal a + intVal b := by
  apply int_rec (fun z => (intVal (a+z) : K) = intVal a + intVal z) _ _ b
  · rw [Int.add_zero, show (intVal 0 : K) = 0 from rfl, arz]
  · intro z
    rw [← Int.add_assoc, intVal_succ, intVal_succ, ← aas, acm (intVal a) (1 : K), aas]
    exact ⟨fun h => congrArg (fun x : K => 1 + x) h, Augment.add_cancel _ _ _⟩
theorem intVal_mul (a b : Int) : (intVal (a*b) : K) = intVal a * intVal b := by
  apply int_rec (fun z => (intVal (a*z) : K) = intVal a * intVal z) _ _ b
  · rw [Int.mul_zero, show (intVal 0 : K) = 0 from rfl, mrz]
  · intro z
    rw [Int.mul_add, Int.mul_one, intVal_add, intVal_succ, mad, mro, acm (intVal (a*z) : K)]
    exact ⟨fun h => congrArg (fun x : K => intVal a + x) h, Augment.add_cancel _ _ _⟩
theorem cancel_scale (bg : Background K) (z : Int) (x : K)
    (hz : z ≠ 0) (eq : intVal z * x = 0) : x = 0 := by
  apply Augment.mul_cancel _ _ _ (intVal_ne bg z hz)
  rw [mcm x,eq,mlz]
theorem right_cancel (x y z : K) (e : x + z = y + z) : x = y := by
  rw [acm x z, acm y z] at e
  exact Augment.add_cancel _ _ _ e
end SpectralCast
open SpectralCast
theorem makeDomain (bg : Background K) :
    ∃ s : Sub K, letI := s; Nonempty (Domain K) := by
  letI s : Sub K := ⟨fun x y => x + -y⟩
  let d : Domain K := {
    scale := fun z x => intVal z * x
    left := alz
    right := arz
    shuffle := exchange
    scale_zero := fun z => mrz _
    one_scale := by
      intro x
      change ((1 : K) + 0) * x = x
      rw [arz,mlo]
    zero_scale := fun x => mlz x
    scale_add := fun _ => mad _
    add_scale := by
      intro z w x
      rw [intVal_add, mac]
    scale_mul := by
      intro z w x
      rw [intVal_mul, mas]
    cancel := cancel_scale bg
    cast := intVal
    scale_as_mul := fun _ _ => rfl
    mul_zero := mrz
    mul_comm := mcm
    mul_assoc := mas
    add_mul := mac
    sub_mul := by
      intro x y z
      change (x + -y) * z = x*z + -(y*z)
      rw [mac,mnl]
    cross := by
      intro x y z
      change (x + -y) + (y + -z) = x + -z
      rw [← aas, aas x,ali,arz]
    diff_add := by
      intro a b c d
      change (a+b) + -(c+d) = (a + -c) + (b + -d)
      rw [nadd, exchange]
    diff_left := by
      intro a b c
      change (a+b) + -(a+c) = b + -c
      rw [nadd,exchange,ari,alz]
    diff_right := by
      intro a b c
      change (a+b) + -(c+b) = a + -c
      rw [nadd,exchange,ari,arz]
    sub_ne := by
      intro x y ne e
      exact ne (right_cancel x y (-y) (e.trans (ari y).symm))
    add_cancel := right_cancel
    mul_cancel := Augment.mul_cancel
  }
  exact ⟨s,⟨d⟩⟩
end SixBase
end
section
namespace NG.Release
open Augment
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem embedded (bg : Background K) {m n : Nat} (hm : 1 ≤ m)
    {G : Fin n → Fin n → Prop} (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (f : Fin m → Fin n) (fi : ∀ i j, f i = f j → i = j) (A : Mat (Fin m) K)
    (sym : GraphSym A) (smp : SMP (List.finRange m) A)
    (sub : ∀ i j, i ≠ j → A i j ≠ 0 → G (f i) (f j)) :
    m ≤ saving K G + rootNumber (List.finRange m) A := by
  induction n with
  | zero => exact Fin.elim0 (f ⟨0,by omega⟩)
  | succ n ih =>
    by_cases out : ∃ v, ∀ i, f i ≠ v
    · obtain ⟨v,vout⟩ := out
      obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun i => skipV_covers v (f i) (vout i))
      have hn : 1 ≤ n := by have := (g ⟨0,by omega⟩).isLt; omega
      have gi (i j) (eq : g i = g j) : i = j := by
        apply fi
        rw [←hg i,←hg j,eq]
      have sm : ∀ i j, i ≠ j → A i j ≠ 0 → erasedGraph G v (g i) (g j) := by
        intro i j ne nz
        change G (skipV v (g i)) (skipV v (g j))
        rw [hg i,hg j]
        exact sub _ _ ne nz
      have h := ih (G:=erasedGraph G v) (fun _ _ => sy _ _) (fun _ => lo _) g gi sm
      exact Nat.le_trans h (Nat.add_le_add_right (H3 bg n G v sy lo hn).1 _)
    have all (v) : ∃ i, f i = v :=
      Classical.byContradiction fun no => out ⟨v,fun i eq => no ⟨i,eq⟩⟩
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice all
    have gf (i) : g (f i) = i := fi _ _ (hg _)
    let l := List.finRange m
    have nd : l.Nodup := List.nodup_finRange _
    have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
    have perm : (l.map f).Perm (List.finRange (n+1)) := by
      apply (List.perm_ext_iff_of_nodup (map_nd l f fi nd) (List.nodup_finRange _)).mpr
      intro i
      exact ⟨fun _ => List.mem_finRange i,fun _ => List.mem_map.mpr ⟨g i,full _,hg i⟩⟩
    have size : m = n+1 := by simpa only [l,List.length_map,List.length_finRange] using perm.length_eq
    let H := fun i j => G (f i) (f j)
    let d := rootNumber (K:=K) l
    let cost := minRoots K (List.finRange (n+1)) G
    have opt : Infimum l H d cost := by
      apply (transport_inf (K:=K) l f g gf hg G cost).mpr
      apply (perm_inf (K:=K) _ _ perm G cost).mpr
      exact goodMin bg _ (List.nodup_finRange _) (fun i => List.mem_finRange i) G sy
    have spec := bg.spectral l nd full
    have build := charts_of_orbit l nd full d (counts_rootNumber l nd full
      (positive_of_cover l spec)) spec (orbitCharts _ nd full (bg.coordinates _ nd full))
    have blank : off H A :=
      fun i j ne no => Classical.byContradiction fun nz => no (sub i j ne nz)
    obtain ⟨B,hb,sb,le⟩ := arbitrarySupergraph l nd full H (fun _ _ => sy _ _) d build A sym blank smp
    have small : cost ≤ d A := Nat.le_trans (opt.1 B ⟨hb,sb⟩) le
    change m ≤ (n+1 - cost) + d A
    omega
theorem embedded_all (bg : Background K) {m n : Nat} (hm : 1 ≤ m)
    {F : Fin m → Fin m → Prop} {G : Fin n → Fin n → Prop}
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (f : Fin m → Fin n) (fi : ∀ i j, f i = f j → i = j) (A : Mat (Fin m) K)
    (va : ValidAll (List.finRange m) F A) (sub : ∀ i j, F i j → G (f i) (f j)) :
    m ≤ allSaving K G + rootNumber (List.finRange m) A := by
  have nd := List.nodup_finRange m
  have full : ∀ i, i ∈ List.finRange m := fun i => List.mem_finRange i
  have v := (valid_iff_all _ nd full (bg.spectral _ nd full) F A).mpr va
  rw [allSaving_eq bg G sy]
  apply embedded bg hm sy lo f fi A v.1.1
  · exact subSMP _ F (graph A) A v.2 (fun i j ne adj => ⟨ne,(v.1.2 i j ne).mpr adj⟩)
  · exact fun i j ne nz => sub i j ((v.1.2 i j ne).mp nz)
end NG.Release
end
section
namespace SixBase.Active
open Augment NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K)
theorem subgraphLaw (bg : Background K) {m : Nat} (G : Fin m → Fin m → Prop)
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i) :
    SubgraphLaw D G (saving K G) := by
  intro A n d f e
  let g := fun i : Fin n => f (label i)
  have gi : ∀ i j, g i = g j → i = j :=
    fun i j eq => label_inj e.range.2 i j (e.injective _ _ eq)
  have sub (i j : Fin n) (ne : i ≠ j) (nz : block D n A i j ≠ 0) : G (g i) (g j) := by
    have a : A (label i) (label j) ≠ 0 := by
      intro no
      apply nz
      unfold block
      rw [no,cast_zero]
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact e.subgraph _ _ ⟨by rw [numbered e.range.2,numbered e.range.2]; exact lt,a⟩
    · exact False.elim (ne (Fin.ext eq))
    · apply sy
      exact e.subgraph _ _ ⟨by rw [numbered e.range.2,numbered e.range.2]; exact gt,
        by rw [e.symmetric (label j) (label i)]; exact a⟩
  have em := NG.Release.embedded bg e.range.1 sy lo g gi (block D n A) (block_sym D A e.symmetric)
    (active_smp D bg e.range A e.symmetric e.padded e.smp) sub
  have few := active_few D bg e.range A e.symmetric e.padded d e.few
  exact Nat.le_trans em (Nat.add_le_add_left few _)
theorem sixTransfer (bg : Background K) : Combined.SixTransfer D :=
  fun G sy lo => subgraphLaw D bg G sy lo
end SixBase.Active
namespace Combined.One
open Augment NG.Release LongPathDegree
open SixBase (Complement)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem sixBase (bg : Background K) : BaseInput K := by
  obtain ⟨s,⟨D⟩⟩ := SixBase.makeDomain bg
  letI := s
  exact Combined.H2 D bg (SixBase.Active.sixTransfer D bg)
theorem q_sum_of_cycle (bg : Background K) (cycles : CycleInput K)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  q_sum bg cycles (sixBase bg) hn G sy lo
end Combined.One
end
section
namespace SignedCycle
variable {V : Type} [Add V] [Zero V]
def finiteSegment : Nat → (Int → V) → V
  | 0, _ => 0
  | k+1, f => finiteSegment k f + f (k : Int)
structure ScalarLaws (V : Type) [Add V] [Zero V] : Prop where
  comm : ∀ x y : V, x + y = y + x
  assoc : ∀ x y z : V, (x + y) + z = x + (y + z)
  add0 : ∀ x : V, x + 0 = x
  cancel : ∀ x y z : V, x + z = y + z → x = y
  torsion : ∀ (n : Nat) (x : V), 1 ≤ n → finiteSegment n (fun _ => x) = 0 → x = 0
private theorem zeroAdd (L : ScalarLaws V) (x : V) : 0 + x = x := by
  rw [L.comm, L.add0]
private theorem interchange (L : ScalarLaws V) (a b c d : V) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [L.assoc, ← L.assoc b, L.comm b c, L.assoc c, ← L.assoc]
private theorem twiceZero (L : ScalarLaws V) {x : V} (h : x+x = 0) : x = 0 := by
  apply L.torsion 2 x (by decide)
  change (0+x)+x = 0
  rw [zeroAdd L, h]
private theorem segmentAdd (L : ScalarLaws V) (n : Nat) (f g : Int → V) :
    finiteSegment n (fun i => f i + g i) = finiteSegment n f + finiteSegment n g := by
  induction n with
  | zero => exact (L.add0 0).symm
  | succ n ih =>
    simp only [finiteSegment]
    rw [ih, interchange L]
private theorem segmentCongr (n : Nat) (f g : Int → V)
    (h : ∀ i : Nat, i < n → f (i : Int) = g (i : Int)) :
    finiteSegment n f = finiteSegment n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteSegment]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
private theorem slide (L : ScalarLaws V) (n : Nat) (f : Int → V) :
    finiteSegment n (fun i => f (i+1)) + f 0 = finiteSegment n f + f (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteSegment, Int.natCast_succ]
    rw [L.assoc, L.comm (f ((n : Int)+1)), ← L.assoc, ih]
private theorem rotate (L : ScalarLaws V) (n k : Nat) (f : Int → V)
    (period : ∀ i, f (i+(n : Int)) = f i) :
    finiteSegment n (fun i => f (i-(k : Int))) = finiteSegment n f := by
  induction k with
  | zero =>
    have eq : (fun i : Int => f (i - ((0 : Nat) : Int))) = f :=
      funext (fun i => congrArg f (by omega))
    rw [eq]
  | succ k ih =>
    let g := fun i : Int => f (i-((k+1 : Nat) : Int))
    have h := slide L n g
    have e : g (n : Int) = g 0 := by
      unfold g
      rw [show (n : Int) - ((k+1 : Nat) : Int) = (0 - ((k+1 : Nat) : Int)) + (n : Int) by omega,
        period]
    rw [e] at h
    have h' := L.cancel _ _ _ h
    have eq : (fun i => g (i+1)) = (fun i => f (i - (k : Int))) := by
      funext i
      exact congrArg f (by omega)
    rw [eq, ih] at h'
    exact h'.symm
abbrev Op (V : Type) := (Int → V) → Int → V
def unitOp : Op V := fun x i => x i
def plusOp (p q : Op V) : Op V := fun x i => p x i + q x i
def step (p : Op V) : Op V := fun x i => p x (i-1) + p x (i+1)
def shift (j : Nat) : Op V := fun x i => x (i-(j : Int)) + x (i+(j : Int))
def power : Nat → Op V → Op V
  | 0, p => p
  | k+1, p => power k (step p)
def pairing (b : Nat) (X : Int → Int → V) (p : Op V) : V :=
  finiteSegment b (fun i => p (X i) i)
private theorem stepAdd (L : ScalarLaws V) (p q : Op V) :
    step (plusOp p q) = plusOp (step p) (step q) := by
  funext x i
  exact interchange L _ _ _ _
private theorem powerAdd (L : ScalarLaws V) (k : Nat) (p q : Op V) :
    power k (plusOp p q) = plusOp (power k p) (power k q) := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => simp only [power, stepAdd L, ih]
private theorem pairAdd (L : ScalarLaws V) (b : Nat) (X : Int → Int → V) (p q : Op V) :
    pairing b X (plusOp p q) = pairing b X p + pairing b X q :=
  segmentAdd L b (fun i => p (X i) i) (fun i => q (X i) i)
theorem recurrence (L : ScalarLaws V) (j : Nat) :
    plusOp (shift (j+2) : Op V) (shift j) = step (shift (j+1)) := by
  funext x i
  simp only [plusOp, step, shift]
  rw [show i-1-((j+1 : Nat) : Int) = i-((j+2 : Nat) : Int) by omega,
      show i-1+((j+1 : Nat) : Int) = i+(j : Int) by omega,
      show i+1-((j+1 : Nat) : Int) = i-(j : Int) by omega,
      show i+1+((j+1 : Nat) : Int) = i+((j+2 : Nat) : Int) by omega]
  rw [L.comm (x (i-(j : Int))) (x (i+(j : Int))), interchange L,
    L.comm (x (i+((j+2 : Nat) : Int))) (x (i-(j : Int)))]
theorem shiftMoments (L : ScalarLaws V) (b : Nat) (X : Int → Int → V)
    (moments : ∀ k, pairing b X (power k unitOp) = 0) :
    ∀ j, pairing b X (shift j) = 0 := by
  let good := fun j : Nat => ∀ k, pairing b X (power k (shift j)) = 0
  have base0 : good 0 := by
    intro k
    have e : (shift 0 : Op V) = plusOp unitOp unitOp := by
      funext x i
      unfold shift plusOp unitOp
      rw [show i - ((0 : Nat) : Int) = i by omega, show i + ((0 : Nat) : Int) = i by omega]
    rw [e, powerAdd L, pairAdd L, moments, L.add0]
  have base1 : good 1 := fun k => moments (k+1)
  have all : ∀ j, good j ∧ good (j+1) := by
    intro j
    induction j with
    | zero => exact ⟨base0, base1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      intro k
      have e := ih.2 (k+1)
      rw [power, ← recurrence L, powerAdd L, pairAdd L, ih.1 k, L.add0] at e
      exact e
  exact fun j => (all j).1 0
def offset (X : Int → Int → V) (j : Nat) (i : Int) : V := X i (i+(j : Int))
private theorem offsetSum (L : ScalarLaws V) (b : Nat) (X : Int → Int → V)
    (symm : ∀ i j, X i j = X j i)
    (period : ∀ i j, X (i+(b : Int)) (j+(b : Int)) = X i j)
    (j : Nat) (moment : pairing b X (shift j) = 0) :
    finiteSegment b (offset X j) = 0 := by
  have per : ∀ i, offset X j (i+(b : Int)) = offset X j i := by
    intro i
    unfold offset
    rw [show i + (b : Int) + (j : Int) = (i+(j : Int)) + (b : Int) by omega, period]
  have eq : (fun i => shift j (X i) i) =
      (fun i => offset X j (i-(j : Int)) + offset X j i) := by
    funext i
    unfold offset shift
    rw [show i-(j : Int)+(j : Int) = i by omega, symm i (i-(j : Int))]
  unfold pairing at moment
  rw [eq, segmentAdd L b (fun i => offset X j (i-(j : Int))) (offset X j),
    rotate L b j (offset X j) per] at moment
  exact twiceZero L moment
omit [Zero V] in
private theorem diagonalRelation (X : Int → Int → V)
    (commute : ∀ i j, X (i-1) j + X (i+1) j = X i (j-1) + X i (j+1))
    (j i : Nat) :
    offset X (j+2) i + offset X j ((i+2 : Nat) : Int) =
      offset X j ((i+1 : Nat) : Int) + offset X (j+2) ((i+1 : Nat) : Int) := by
  have e := commute ((i+1 : Nat) : Int) ((i : Int)+((j+2 : Nat) : Int))
  unfold offset
  rw [show ((i+1 : Nat) : Int)-1 = (i : Int) by omega,
    show ((i+1 : Nat) : Int)+1 = ((i+2 : Nat) : Int) by omega,
    show (i : Int)+((j+2 : Nat) : Int)-1 = ((i+1 : Nat) : Int)+(j : Int) by omega,
    show (i : Int)+((j+2 : Nat) : Int)+1 =
      ((i+1 : Nat) : Int)+((j+2 : Nat) : Int) by omega] at e
  rw [show ((i+2 : Nat) : Int)+(j : Int) = (i : Int)+((j+2 : Nat) : Int) by omega]
  exact e
theorem cycleKernel (L : ScalarLaws V) (b : Nat) (hb : 1 ≤ b) (X : Int → Int → V)
    (symm : ∀ i j, X i j = X j i)
    (period : ∀ i j, X (i+(b : Int)) (j+(b : Int)) = X i j)
    (diag : ∀ i, X i i = 0) (edges : ∀ i, X i (i+1) = 0)
    (commute : ∀ i j, X (i-1) j + X (i+1) j = X i (j-1) + X i (j+1))
    (moments : ∀ k, pairing b X (power k unitOp) = 0) :
    ∀ i j : Fin b, X (i.val : Int) (j.val : Int) = 0 := by
  have sums : ∀ j, finiteSegment b (offset X j) = 0 :=
    fun j => offsetSum L b X symm period j (shiftMoments L b X moments j)
  let zeroD := fun j : Nat => ∀ i : Nat, offset X j (i : Int) = 0
  have all : ∀ j, zeroD j ∧ zeroD (j+1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, fun i => edges i⟩
      intro i
      unfold offset
      rw [show (i : Int) + ((0 : Nat) : Int) = (i : Int) by omega]
      exact diag _
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have const : ∀ i : Nat, offset X (j+2) (i : Int) = offset X (j+2) 0 := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih' =>
          have e := diagonalRelation X commute j i
          rw [ih.1 (i+2), ih.1 (i+1), L.add0, zeroAdd L] at e
          exact e.symm.trans ih'
      have sum := sums (j+2)
      rw [segmentCongr b (offset X (j+2)) (fun _ => offset X (j+2) 0)
        (fun i _ => const i)] at sum
      exact fun i => (const i).trans (L.torsion b _ hb sum)
  have upper : ∀ i j : Nat, i ≤ j → X (i : Int) (j : Int) = 0 := by
    intro i j hij
    have e := (all (j-i)).1 i
    unfold offset at e
    rw [show (i : Int) + ((j-i : Nat) : Int) = (j : Int) by omega] at e
    exact e
  intro i j
  rcases Nat.le_total i.val j.val with le | le
  · exact upper _ _ le
  · rw [symm]
    exact upper _ _ le
theorem evenRelation [Neg V] (neg : ∀ a : V, a + -a = 0)
    (h : Nat) (x : Int → V) (sign : ∀ i, x (i + ((2*h : Nat) : Int)) = -x i) :
    ∀ i, shift h x i = 0 := by
  intro i
  unfold shift
  rw [show i+(h : Int) = i-(h : Int)+((2*h : Nat) : Int) by omega, sign, neg]
theorem oddRelation [Neg V] (L : ScalarLaws V) (neg : ∀ a : V, a + -a = 0)
    (h : Nat) (x : Int → V) (sign : ∀ i, x (i + ((2*h+1 : Nat) : Int)) = -x i) :
    ∀ i, shift (h+1) x i + shift h x i = 0 := by
  intro i
  unfold shift
  rw [L.comm (x (i-(h : Int))) (x (i+(h : Int))), interchange L,
      L.comm (x (i+((h+1 : Nat) : Int))) (x (i-(h : Int))),
      show i+(h : Int) = i-((h+1 : Nat) : Int)+((2*h+1 : Nat) : Int) by omega,
      show i+((h+1 : Nat) : Int) = i-(h : Int)+((2*h+1 : Nat) : Int) by omega,
      sign, sign, neg, neg, L.add0]
theorem clawKernel (L : ScalarLaws V) (a b c : V)
    (ab : a+b = 0) (ac : a+c = 0) (bc : b+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : a = b := L.cancel a b c (ac.trans bc.symm)
  subst b
  have ha := twiceZero L ab
  subst a
  rw [zeroAdd L] at ac
  exact ⟨rfl, rfl, ac⟩
omit [Add V] in
theorem diagonalKernel {n : Nat} (mul : V → V → V)
    (cancel : ∀ a b t, mul a t = mul b t → a = b ∨ t = 0)
    (d : Fin n → V) (hd : Function.Injective d) (X : Fin n → Fin n → V)
    (diag : ∀ i, X i i = 0)
    (commute : ∀ i j, mul (d i) (X i j) = mul (d j) (X i j)) :
    ∀ i j, X i j = 0 := by
  intro i j
  rcases cancel _ _ _ (commute i j) with e | z
  · rw [hd e, diag]
  · exact z
end SignedCycle
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
def Adj {b : Nat} (i j : Fin b) : Prop :=
  i.val+1 = j.val ∨ j.val+1 = i.val ∨ (i.val+1 = b ∧ j.val = 0) ∨ (j.val+1 = b ∧ i.val = 0)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
private theorem total_last {I : Type} (l : List I) (i : I) (f : I → K) :
    total (l ++ [i]) f = total l f + f i := by
  induction l with
  | nil => simp only [List.nil_append,total,alz,arz]
  | cons x l ih => rw [List.cons_append,total,ih,total,aas]
theorem segment_fin (b : Nat) (f : Int → K) :
    finiteSegment b f = total (List.finRange b) (fun i => f (i.val : Int)) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    rw [finiteSegment, ih, List.finRange_succ_last, total_last,total_map]
    rfl
theorem scalar_laws (bg : Background K) : ScalarLaws K := by
  refine ⟨acm,aas,arz,?_,?_⟩
  · intro x y z e
    exact add_cancel z x y ((acm _ _).trans (e.trans (acm _ _)))
  intro n x hn h
  apply Classical.byContradiction
  intro hx
  let l := List.finRange n
  have pos := positive_of_cover l (bg.spectral l (List.nodup_finRange n) (fun i => List.mem_finRange i))
  apply pos (fun _ => x) ⟨⟨0,by omega⟩,hx⟩
  rw [segment_fin] at h
  change total l (fun _ => x) = 0 at h
  rw [total_mul l x (fun _ => x),h,mrz]
private def size (b : Nat) (i : Int) := if i < 0 then (-i).toNat + b else i.toNat
theorem period_ind (hb : 3 ≤ b) (P : Int → Prop)
    (base : ∀ i : Fin b, P (i.val : Int))
    (step : ∀ i, P (i+b) ↔ P i) (i : Int) : P i := by
  by_cases neg : i < 0
  · exact (step i).mp (period_ind hb P base step (i+b))
  by_cases small : i < b
  · have e := base ⟨i.toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg (show 0 ≤ i by omega)] using e
  · have e := (step (i-b)).mpr (period_ind hb P base step (i-b))
    rw [show i-(b : Int)+b = i by omega] at e
    exact e
termination_by size b i
decreasing_by all_goals unfold size; split <;> omega
def extV (hb : 3 ≤ b) (x : Fin b → K) (i : Int) : K :=
  if h : i < 0 then -(extV hb x (i+b))
  else if e : i < b then x ⟨i.toNat, by omega⟩
  else -(extV hb x (i-b))
termination_by size b i
decreasing_by all_goals unfold size; split <;> omega
omit [Zero K] [One K] [Add K] [Mul K] [Scalar K] in
theorem ext_fin (hb : 3 ≤ b) (x : Fin b → K) (i : Fin b) :
    extV hb x (i.val : Int) = x i := by
  rw [extV,dif_neg (show ¬ (i.val : Int) < 0 by omega),dif_pos (show (i.val : Int) < b by omega)]
  rfl
theorem ext_period (hb : 3 ≤ b) (x : Fin b → K) (i : Int) :
    extV hb x (i+b) = -(extV hb x i) := by
  by_cases neg : i < 0
  · rw [extV.eq_def hb x i,dif_pos neg,nn]
  · rw [extV.eq_def hb x (i+b),dif_neg (show ¬i+(b:Int) < 0 by omega),
        dif_neg (show ¬i+(b:Int) < b by omega),show i+(b:Int)-b = i by omega]
theorem anti_eq (hb : 3 ≤ b) {x y : Int → K}
    (px : ∀ i, x (i+b) = -(x i)) (py : ∀ i, y (i+b) = -(y i))
    (base : ∀ i : Fin b, x i.val = y i.val) (i : Int) : x i = y i := by
  apply period_ind hb (fun i => x i = y i) base _ i
  intro j
  rw [px,py]
  exact ⟨fun h => by simpa only [nn] using congrArg Neg.neg h, congrArg Neg.neg⟩
theorem ext_neg (hb : 3 ≤ b) (x : Fin b → K) (i : Int) :
    extV hb (fun j => -x j) i = -extV hb x i := by
  apply anti_eq hb (ext_period hb _) (y := fun j => -extV hb x j) _ _ i
  · intro j
    rw [ext_period]
  · intro j
    rw [ext_fin,ext_fin]
def extM (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) : K :=
  extV hb (fun k => extV hb (Y k) j) i
omit [Zero K] [One K] [Add K] [Mul K] [Scalar K] in
theorem extM_fin (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i : Fin b) :
    extM hb Y (i.val : Int) = extV hb (Y i) := by
  funext j
  rw [extM,ext_fin]
theorem per_left (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    extM hb Y (i+b) j = -extM hb Y i j :=
  ext_period hb _ i
theorem per_right (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    extM hb Y i (j+b) = -extM hb Y i j := by
  unfold extM
  simp only [ext_period,ext_neg]
theorem per_both (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    extM hb Y (i+b) (j+b) = extM hb Y i j := by
  rw [per_left,per_right,nn]
theorem sym_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y) (i j : Int) :
    extM hb Y i j = extM hb Y j i := by
  apply anti_eq hb (fun t => per_left hb Y t j) (fun t => per_right hb Y j t) _ i
  intro s
  apply anti_eq hb (fun t => per_right hb Y s.val t) (fun t => per_left hb Y t s.val) _ j
  intro t
  simp only [extM,ext_fin]
  exact sy s t
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
def edge (i j : Fin b) : K :=
  if i.val+1 = j.val then 1 else if i.val+1=b ∧ j.val=0 then -1 else 0
def cycleA (b : Nat) : Mat (Fin b) K :=
  fun i j => edge j i + edge i j
def act (x : Fin b → K) (i : Fin b) : K :=
  mv (List.finRange b) (cycleA b) i x
theorem pattern (hb : 3 ≤ b) : exactGraph Adj (cycleA b : Mat (Fin b) K) := by
  have n : -(1 : K) ≠ 0 := fun h => o_ne (K := K) (by
    have e := congrArg Neg.neg h
    rwa [nn,nz] at e)
  constructor
  · exact fun i j => acm _ _
  intro i j _
  unfold cycleA edge Adj
  by_cases p : i.val+1=j.val
  · rw [if_pos p,if_neg (show j.val+1≠i.val by omega),
        if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),alz]
    exact ⟨fun _ => .inl p, fun _ => o_ne⟩
  rw [if_neg p]
  by_cases q : j.val+1=i.val
  · rw [if_pos q, if_neg (show ¬(i.val+1=b ∧ j.val=0) by omega),arz]
    exact ⟨fun _ => .inr (.inl q), fun _ => o_ne⟩
  rw [if_neg q]
  by_cases r : i.val+1=b ∧ j.val=0
  · rw [if_pos r,if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),alz]
    exact ⟨fun _ => .inr (.inr (.inl r)), fun _ => n⟩
  rw [if_neg r,arz]
  by_cases s : j.val+1=b ∧ i.val=0
  · rw [if_pos s]
    exact ⟨fun _ => .inr (.inr (.inr s)), fun _ => n⟩
  rw [if_neg s]
  exact ⟨fun h => False.elim (h rfl),fun h => False.elim (by omega)⟩
private theorem plus_row (hb : 3 ≤ b) (x : Fin b → K) (i : Fin b) :
    total (List.finRange b) (fun j => edge i j * x j) = extV hb x (i.val+1) := by
  by_cases s : i.val+1 < b
  · let z : Fin b := ⟨i.val+1,s⟩
    rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
    · rw [edge, if_pos (show i.val+1=z.val from rfl),mlo]
      exact (ext_fin hb x z).symm
    intro j _ ne
    have h : i.val+1≠j.val := fun e => ne (Fin.ext e.symm)
    rw [edge,if_neg h,if_neg (show ¬(i.val+1=b ∧ j.val=0) by omega),mlz]
  let z : Fin b := ⟨0,by omega⟩
  have hz : z.val = 0 := rfl
  rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
  · rw [edge, if_neg (show i.val+1≠z.val by omega),
        if_pos (show i.val+1=b ∧ z.val=0 by omega),mnl,mlo,
        show (i.val : Int)+1=(z.val : Int)+b by omega,ext_period,ext_fin]
  intro j _ ne
  have h : j.val≠z.val := fun e => ne (Fin.ext e)
  rw [edge,if_neg (show i.val+1≠j.val by omega),if_neg (show ¬(i.val+1=b ∧ j.val=0) by omega),mlz]
private theorem minus_row (hb : 3 ≤ b) (x : Fin b → K) (i : Fin b) :
    total (List.finRange b) (fun j => edge j i * x j) = extV hb x (i.val-1) := by
  by_cases s : i.val=0
  · let z : Fin b := ⟨b-1,by omega⟩
    have hz : z.val+1 = b := by dsimp [z]; omega
    rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
    · rw [edge, if_neg (show z.val+1≠i.val by omega),if_pos (And.intro hz s),mnl,mlo]
      rw [← ext_fin hb x z,show (z.val : Int)=i.val-1+(b:Int) by omega,ext_period,nn]
    intro j _ ne
    have h : j.val≠z.val := fun e => ne (Fin.ext e)
    rw [edge,if_neg (show j.val+1≠i.val by omega),if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),mlz]
  let z : Fin b := ⟨i.val-1,by omega⟩
  have hz : z.val+1=i.val := by dsimp [z]; omega
  rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
  · rw [edge,if_pos hz,mlo,show (i.val : Int)-1=(z.val : Int) by omega,ext_fin]
  intro j _ ne
  have h : j.val≠z.val := fun e => ne (Fin.ext e)
  rw [edge,if_neg (show j.val+1≠i.val by omega),if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),mlz]
theorem act_ext (hb : 3 ≤ b) (x : Fin b → K) (i : Int) :
    extV hb (act x) i = extV hb x (i-1) + extV hb x (i+1) := by
  apply anti_eq hb (ext_period hb (act x))
    (y := fun j => extV hb x (j-1) + extV hb x (j+1)) _ _ i
  · intro j
    rw [show j+(b:Int)-1=j-1+b by omega,show j+(b:Int)+1=j+1+b by omega,
        ext_period,ext_period,nadd]
  intro j
  rw [ext_fin,act,mv]
  simp only [cycleA,mac,total_add,plus_row hb x j,minus_row hb x j]
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
theorem diag_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K) (d : ∀ i, Y i i = 0) (i : Int) :
    extM hb Y i i = 0 := by
  apply period_ind hb (fun t => extM hb Y t t = 0) _ _ i
  · intro t
    rw [extM_fin,ext_fin,d]
  · intro t
    rw [per_both]
theorem edge_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K)
    (e : ∀ i j, (cycleA b : Mat (Fin b) K) i j ≠ 0 → Y i j = 0) (i : Int) :
    extM hb Y i (i+1) = 0 := by
  apply period_ind hb (fun t => extM hb Y t (t+1) = 0) _ _ i
  · intro t
    rw [extM_fin]
    by_cases h : t.val+1 < b
    · let z : Fin b := ⟨t.val+1,h⟩
      have hz : t.val+1 = z.val := rfl
      rw [show (t.val : Int)+1 = z.val by omega,ext_fin]
      exact e t z (((pattern hb).2 t z (by omega)).mpr (.inl hz))
    let z : Fin b := ⟨0,by omega⟩
    have hz : z.val = 0 := rfl
    have w := e t z (((pattern hb).2 t z (by omega)).mpr
      (.inr (.inr (.inl ⟨by omega,hz⟩))))
    rw [show (t.val : Int)+1 = z.val+(b:Int) by omega,ext_period,ext_fin,w,nz]
  · intro t
    rw [show t+(b:Int)+1=t+1+b by omega,per_both]
private def wave (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :=
  extM hb Y i (j-1) + extM hb Y i (j+1)
private theorem wave_left (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    wave hb Y (i+b) j = -wave hb Y i j := by
  unfold wave
  rw [per_left,per_left,nadd]
private theorem wave_right (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    wave hb Y i (j+b) = -wave hb Y i j := by
  unfold wave
  rw [show j+(b:Int)-1=j-1+b by omega,show j+(b:Int)+1=j+1+b by omega,
      per_right,per_right,nadd]
private theorem wave_fin (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Fin b) :
    wave hb Y i.val j.val = act (Y i) j := by
  unfold wave
  rw [extM_fin,← act_ext,ext_fin]
private theorem act_comm (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (cm : mm (List.finRange b) (cycleA b) Y = mm (List.finRange b) Y (cycleA b))
    (i j : Fin b) : act (Y j) i = act (Y i) j := by
  calc
    _ = mm (List.finRange b) (cycleA b) Y i j := by
      apply total_eq
      intro t _
      rw [sy j t]
    _ = mm (List.finRange b) Y (cycleA b) i j := by rw [cm]
    _ = act (Y i) j := by
      apply total_eq
      intro t _
      rw [mcm, (pattern (K := K) hb).1 t j]
theorem commute_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (cm : mm (List.finRange b) (cycleA b) Y = mm (List.finRange b) Y (cycleA b))
    (i j : Int) :
    extM hb Y (i-1) j + extM hb Y (i+1) j = extM hb Y i (j-1) + extM hb Y i (j+1) := by
  rw [sym_ext hb Y sy (i-1) j,sym_ext hb Y sy (i+1) j]
  change wave hb Y j i = wave hb Y i j
  apply anti_eq hb (x := fun t => wave hb Y j t) (y := fun t => wave hb Y t j)
    (wave_right hb Y j) (fun t => wave_left hb Y t j) _ i
  intro s
  apply anti_eq hb (x := fun t => wave hb Y t s.val) (y := fun t => wave hb Y s.val t)
    (fun t => wave_left hb Y t s.val) (wave_right hb Y s.val) _ j
  intro t
  rw [wave_fin,wave_fin]
  exact act_comm hb Y sy cm s t
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
omit [Zero K] [One K] [Neg K] [Mul K] [Scalar K] in
private theorem power_step (k : Nat) (p : Op K) :
    power (k+1) p = step (power k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (step p)
theorem power_ext (hb : 3 ≤ b) (A : Mat (Fin b) K)
    (ha : ∀ (x : Fin b → K) (i : Int),
      extV hb (fun j => mv (List.finRange b) A j x) i =
        extV hb x (i-1) + extV hb x (i+1))
    (x : Fin b → K) (k : Nat) :
    power k unitOp (extV hb x) =
      extV hb (fun i => mv (List.finRange b) (mpow (List.finRange b) A k) i x) := by
  let l := List.finRange b
  induction k with
  | zero =>
    change extV hb x = extV hb _
    apply congrArg (extV hb)
    funext i
    symm
    unfold mv
    rw [total_single _ (List.nodup_finRange b) _ i (List.mem_finRange i)]
    · simp [mpow,mlo]
    · intro j _ ne
      simp only [mpow, if_neg (Ne.symm ne), mlz]
  | succ k ih =>
    let C : Mat (Fin b) K := fun i _ => x i
    let y := fun i => mv l (mpow l A k) i x
    have ea : (fun i => mv l (mpow l A (k+1)) i x) = (fun i => mv l A i y) := by
      funext i
      change mm l (mm l A (mpow l A k)) C i i = mm l A (mm l (mpow l A k) C) i i
      rw [mm_assoc]
    rw [power_step, ea]
    funext i
    unfold step
    rw [ih]
    exact (ha y i).symm
theorem pairing_trace (hb : 3 ≤ b) (A : Mat (Fin b) K)
    (ha : ∀ (x : Fin b → K) (i : Int),
      extV hb (fun j => mv (List.finRange b) A j x) i =
        extV hb x (i-1) + extV hb x (i+1))
    (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (k : Nat) : pairing b (extM hb Y) (power k unitOp) =
      trm (List.finRange b) Y (mpow (List.finRange b) A k) := by
  rw [trm_swap, pairing, segment_fin]
  apply total_eq
  intro i _
  rw [extM_fin, power_ext hb A ha, ext_fin]
  apply total_eq
  intro j _
  rw [sy i j]
theorem moments (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (tr : ∀ k, trm (List.finRange b) Y (mpow (List.finRange b) (cycleA b) k) = 0)
    (k : Nat) : pairing b (extM hb Y) (power k unitOp) = 0 :=
  (pairing_trace hb (cycleA b) (act_ext hb) Y sy k).trans (tr k)
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def cheb (r : K) : Nat → K
  | 0 => 1+1
  | 1 => r
  | n+2 => r * cheb r (n+1) + -cheb r n
def Leading : Nat → (K → K) → K → Prop
  | 0, f, a => ∀ x, f x = a
  | n+1, f, a => ∀ x, ∃ g : K → K, Leading n g a ∧
      ∀ y, f y + -f x = g y * (y + -x)
theorem const_leading (n : Nat) (a : K) : Leading (n+1) (fun _ => a) 0 := by
  induction n generalizing a with
  | zero =>
    rw [Leading]
    exact fun _ => ⟨fun _ => 0, fun _ => rfl, fun _ => (ari a).trans (mlz _).symm⟩
  | succ n ih =>
    rw [Leading]
    exact fun _ => ⟨fun _ => 0, ih 0, fun _ => (ari a).trans (mlz _).symm⟩
theorem Leading.raise {n : Nat} {f : K → K} {a : K} (h : Leading n f a) :
    Leading (n+1) f 0 := by
  induction n generalizing f with
  | zero =>
    rw [Leading] at h
    rw [Leading]
    intro x
    refine ⟨fun _ => 0,fun _ => rfl,?_⟩
    intro y
    rw [h, h, ari, mlz]
  | succ n ih =>
    rw [Leading] at h
    rw [Leading]
    intro x
    obtain ⟨g,hg,eq⟩ := h x
    exact ⟨g,ih hg,eq⟩
theorem Leading.neg {n : Nat} {f : K → K} {a : K} (h : Leading n f a) :
    Leading n (fun x => -f x) (-a) := by
  induction n generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    exact fun x => congrArg Neg.neg (h x)
  | succ n ih =>
    rw [Leading] at h ⊢
    intro x
    obtain ⟨g,hg,eq⟩ := h x
    refine ⟨_,ih hg,?_⟩
    intro y
    rw [← nadd, eq, mnl]
theorem Leading.add {n : Nat} {f g : K → K} {a b : K}
    (h : Leading n f a) (p : Leading n g b) :
    Leading n (fun x => f x + g x) (a+b) := by
  induction n generalizing f g with
  | zero =>
    rw [Leading] at h p ⊢
    intro x
    rw [h,p]
  | succ n ih =>
    rw [Leading] at h p ⊢
    intro x
    obtain ⟨F,hF,eF⟩ := h x
    obtain ⟨G,hG,eG⟩ := p x
    refine ⟨_,ih hF hG,?_⟩
    intro y
    rw [nadd, exchange, eF, eG, mac]
theorem Leading.mulX {n : Nat} {f : K → K} {a : K} (h : Leading n f a) :
    Leading (n+1) (fun x => x*f x) a := by
  induction n generalizing f with
  | zero =>
    rw [Leading] at h
    rw [Leading]
    intro x
    refine ⟨fun _ => a,fun _ => rfl,?_⟩
    intro y
    rw [h, h, mcm a, mac, mnl]
  | succ n ih =>
    rw [Leading] at h
    rw [Leading]
    intro x
    obtain ⟨g,hg,eq⟩ := h x
    have shape := (ih hg).add (const_leading n (f x))
    rw [arz] at shape
    refine ⟨_,shape,?_⟩
    intro y
    calc
      y * f y + -(x*f x) = (y*f y + -(y*f x)) + (y*f x + -(x*f x)) := by
        rw [aas, ← aas (-(y*f x)), ali, alz]
      _ = y * (g y * (y + -x)) + f x * (y + -x) := by
        rw [← eq, mad, mnr, mcm (f x), mac, mnl]
      _ = (y*g y + f x) * (y + -x) := by rw [mac,mas]
theorem cheb_leading (n : Nat) :
    Leading (n+1) (fun r : K => cheb r n) 0 ∧
    Leading (n+1) (fun r : K => cheb r (n+1)) 1 := by
  induction n with
  | zero =>
    refine ⟨const_leading 0 (1+1),?_⟩
    rw [Leading]
    intro x
    refine ⟨fun _ => 1,fun _ => rfl,?_⟩
    intro y
    rw [mlo,cheb,cheb]
  | succ n ih =>
    refine ⟨ih.2.raise,?_⟩
    have h := ih.2.mulX.add ih.1.raise.neg
    rw [nz,arz] at h
    exact h
theorem Leading.root_bound {n : Nat} {f : K → K} (h : Leading n f 1)
    (d : Nat) (ev : Nat → K)
    (sep : ∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j)
    (roots : ∀ i, i < d → f (ev i) = 0) : d ≤ n := by
  induction n generalizing f d with
  | zero =>
    by_cases hd : d = 0
    · omega
    rw [Leading] at h
    exact False.elim (o_ne ((h _).symm.trans (roots 0 (by omega))))
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Leading] at h
      obtain ⟨g,hg,e⟩ := h (ev d)
      apply Nat.succ_le_succ
      apply ih hg d (fun i hi j hj => sep i (by omega) j (by omega))
      intro i hi
      have ne : ev i + -ev d ≠ 0 := by
        intro sum
        have same := zero_of_sum _ _ sum
        have := congrArg Neg.neg same
        rw [nn,nn] at this
        exact sep i (by omega) d (by omega) (by omega) this.symm
      have he := e (ev i)
      rw [roots i (by omega),roots d (by omega),nz,arz] at he
      exact Augment.mul_cancel _ _ _ ne (he.symm.trans (mlz _).symm)
theorem polyCount {I : Type} (l : List I) (A : Mat I K) (b : Nat) (hb : 3 ≤ b)
    (he : ∀ r, Root l A r → ∀ h : Nat, b = 2*h → cheb r h = 0)
    (ho : ∀ r, Root l A r → ∀ h : Nat, b = 2*h+1 → cheb r (h+1) + cheb r h = 0) :
    rootNumber l A ≤ (b+1)/2 := by
  classical
  by_cases p : ∃ d, Counts l A d
  · obtain ⟨d,hd⟩ := p
    rw [rootNumber_eq _ _ _ hd]
    obtain ⟨ev,sep,eq⟩ := hd
    have root (i : Nat) (hi : i < d) : Root l A (ev i) := (eq _).mpr ⟨i,hi,rfl⟩
    let t := b/2
    by_cases even : b = 2*t
    · have e := (cheb_leading (K:=K) (t-1)).2
      rw [show (b+1)/2 = t-1+1 by omega]
      exact e.root_bound d ev sep (fun i hi => he _ (root i hi) _ (by omega))
    · obtain ⟨p,q⟩ := cheb_leading (K:=K) t
      have e := q.add p
      rw [arz] at e
      rw [show (b+1)/2 = t+1 by omega]
      exact e.root_bound d ev sep (fun i hi => ho _ (root i hi) _ (by omega))
  · unfold rootNumber
    rw [dif_neg p]
    exact Nat.zero_le _
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem shift_cheb (laws : ScalarLaws K) (x : Int → K) (r : K)
    (e : ∀ i, x (i-1) + x (i+1) = r * x i) (j : Nat) (i : Int) :
    shift j x i = cheb r j * x i := by
  let P := fun n : Nat => ∀ t, shift n x t = cheb r n * x t
  have pair : ∀ n, P n ∧ P (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro t
        unfold shift
        rw [cheb, mac, mlo, show t - ((0 : Nat) : Int) = t by omega,
          show t + ((0 : Nat) : Int) = t by omega]
      · intro t
        exact e t
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      intro t
      have a := congrFun (congrFun (recurrence laws n) x) t
      change shift (n+2) x t + shift n x t =
        shift (n+1) x (t-1) + shift (n+1) x (t+1) at a
      rw [ih.1 t, ih.2 (t-1), ih.2 (t+1), ← mad, e t, ← mas, mcm (cheb r (n+1)) r] at a
      change shift (n+2) x t = cheb r (n+2) * x t
      rw [cheb, mac, mnl, ← a, aas, ari, arz]
  exact (pair j).1 i
theorem even_cheb (laws : ScalarLaws K) (x : Int → K) (r : K) (nx : ∃ i, x i ≠ 0)
    (e : ∀ i, x (i-1) + x (i+1) = r * x i) (h : Nat)
    (p : ∀ i : Int, x (i+↑(2*h : Nat)) = -x i) : cheb r h = 0 := by
  obtain ⟨i,hi⟩ := nx
  apply Augment.mul_cancel _ _ _ hi
  rw [mlz, ← shift_cheb laws x r e]
  exact evenRelation ari h x p i
theorem odd_cheb (laws : ScalarLaws K) (x : Int → K) (r : K) (nx : ∃ i, x i ≠ 0)
    (e : ∀ i, x (i-1) + x (i+1) = r * x i) (h : Nat)
    (p : ∀ i : Int, x (i+↑(2*h+1 : Nat)) = -x i) :
    cheb r (h+1) + cheb r h = 0 := by
  obtain ⟨i,hi⟩ := nx
  apply Augment.mul_cancel _ _ _ hi
  rw [mlz, mac, ← shift_cheb laws x r e, ← shift_cheb laws x r e]
  exact oddRelation laws ari h x p i
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
theorem valid (bg : Background K) (hb : 3 ≤ b) :
    ValidAll (List.finRange b) Adj (cycleA b : Mat (Fin b) K) := by
  refine ⟨pattern hb, ?_⟩
  intro Y sy d e cm tr
  funext i j
  have z := cycleKernel (scalar_laws bg) b (by omega) (extM hb Y)
    (sym_ext hb Y sy) (per_both hb Y) (diag_ext hb Y d) (edge_ext hb Y e)
    (commute_ext hb Y sy cm) (moments hb Y sy tr) i j
  rwa [extM_fin,ext_fin] at z
theorem eigen_ext (hb : 3 ≤ b) (x : Fin b → K) (r : K)
    (e : Eigen (List.finRange b) (cycleA b) r x) (i : Int) :
    extV hb x (i-1) + extV hb x (i+1) = r * extV hb x i := by
  rw [← act_ext]
  apply anti_eq hb (ext_period hb (act x)) (y := fun j => r * extV hb x j) _ _ i
  · intro j
    rw [ext_period,mnr]
  intro j
  rw [ext_fin,ext_fin]
  exact e j
theorem few (bg : Background K) (hb : 3 ≤ b) :
    rootNumber (List.finRange b) (cycleA b : Mat (Fin b) K) ≤ (b+1)/2 := by
  apply polyCount _ _ b hb
  · rintro r ⟨x,e,i,n⟩ h bh
    have nx : ∃ t, extV hb x t ≠ 0 := ⟨i.val,by rwa [ext_fin]⟩
    apply even_cheb (scalar_laws bg) _ _ nx (eigen_ext hb x r e)
    rw [← bh]
    exact ext_period hb x
  rintro r ⟨x,e,i,n⟩ h bh
  have nx : ∃ t, extV hb x t ≠ 0 := ⟨i.val,by rwa [ext_fin]⟩
  apply odd_cheb (scalar_laws bg) _ _ nx (eigen_ext hb x r e)
  rw [← bh]
  exact ext_period hb x
theorem realize (bg : Background K) (b : Nat) (hb : 3 ≤ b) :
    ∃ A : Mat (Fin b) K, ValidAll (List.finRange b) Adj A ∧
      rootNumber (List.finRange b) A ≤ (b+1)/2 :=
  ⟨cycleA b,valid bg hb,few bg hb⟩
end NG.CycleReal
end
section
namespace Combined.One
open Augment NG.Release LongPathDegree
open SixBase (Complement)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem cycleInput (bg : Background K) : CycleInput K := by
  intro n _ G sy lo b f hc
  obtain ⟨A,va,h⟩ := NG.CycleReal.realize bg b hc.1
  have sub (i j) (hij : NG.CycleReal.Adj i j) : G (f i) (f j) := by
    rcases hij with e|e|⟨a,d⟩|⟨a,d⟩
    · exact hc.2.1.2 _ _ e.symm
    · exact sy _ _ (hc.2.1.2 _ _ e.symm)
    · exact hc.2.2 _ _ a d
    · exact sy _ _ (hc.2.2 _ _ a d)
  have v := embedded_all bg (Nat.le_trans (by decide : 1 ≤ 3) hc.1) sy lo f hc.2.1.1 A va sub
  change b/2 ≤ allSaving K G
  omega
theorem general (bg : Background K) {n : Nat} (hn : 6 ≤ n) (G : GraphRel n)
    (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  q_sum_of_cycle bg (cycleInput bg) hn G sy lo
theorem from_scalars {R : Type} [Zero R] [Add R] [LE R]
    (spec : ∀ {J : Type} [DecidableEq J] (l : List J), l.Nodup → (∀ j, j ∈ l) →
      ∀ A : Mat J K, Augment.GraphSym A → SpectralCover l A)
    (setup : ∀ I : Type, (∃ l : List I, ∀ i, i ∈ l) → Nonempty (NG.Finite.Euclidean K R I))
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  general ⟨spec,fun l nd full => NG.Finite.coordinate setup l nd full⟩ hn G sy lo
end Combined.One
end
end
end
section
open Matrix
namespace NG.Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem cover (A : Matrix ι ι ℝ) (h : A.IsSymm) (z : ι → ℝ)
    (nz : ∃ i, z i ≠ 0) :
    ∃ (r : ℝ) (x : ι → ℝ), A *ᵥ x = r • x ∧ x ⬝ᵥ z ≠ 0 := by
  have H : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr h
  let U : Matrix ι ι ℝ := H.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    have hu : U * star U = 1 := H.eigenvectorUnitary.property.2
    change U * Uᴴ = 1 at hu
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  by_contra no
  have zero : Uᵀ *ᵥ z = 0 := by
    funext j
    change Uᵀ j ⬝ᵥ z = 0
    rw [show Uᵀ j = ⇑(H.eigenvectorBasis j) from H.eigenvectorUnitary_transpose_apply j]
    by_contra hn
    exact no ⟨_,_,H.mulVec_eigenvectorBasis j,hn⟩
  obtain ⟨i,hi⟩ := nz
  have eq := congrArg (fun x => U *ᵥ x) zero
  change U *ᵥ (Uᵀ *ᵥ z) = U *ᵥ 0 at eq
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at eq
  exact hi (congrFun eq i)
theorem root_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    r ∈ A.charpoly.roots.toFinset ↔
    ∃ x : ι → ℝ, x ≠ 0 ∧ A *ᵥ x = r • x := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  apply exists_congr
  intro x
  have sc : Matrix.scalar ι r *ᵥ x = r • x := by
    funext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.sub_mulVec, sub_eq_zero, sc]
  exact and_congr Iff.rfl eq_comm
end NG.Real
end
section
section
open Matrix Augment NG.Release
namespace NG.Bridge
noncomputable section
instance scalarReal : Augment.Scalar ℝ where
  o_ne := one_ne_zero
  acm := add_comm
  aas := add_assoc
  arz := add_zero
  ari := add_neg_cancel
  mcm := mul_comm
  mas := mul_assoc
  mrz := mul_zero
  mro := mul_one
  mad := mul_add
  solve := fun b a h => ⟨a/b, div_mul_cancel₀ a h⟩
  avoid := by
    intro l
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset l.toFinset
    exact ⟨x,fun h => hx (List.mem_toFinset.mpr h)⟩
  two := by
    intro a h
    exact (mul_eq_zero.mp ((two_mul a).trans h)).resolve_left two_ne_zero
variable {I : Type} [DecidableEq I]
theorem total_sum [Fintype I] (l : List I) (nd : l.Nodup)
    (full : ∀ i, i ∈ l) (f : I → ℝ) :
    Augment.total l f = ∑ i, f i := by
  have aux (xs : List I) (nx : xs.Nodup) : Augment.total xs f = ∑ i ∈ xs.toFinset, f i := by
    induction xs with
    | nil => simp [Augment.total]
    | cons a xs ih =>
      obtain ⟨ha,h⟩ := List.nodup_cons.mp nx
      rw [Augment.total,List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih h]
  have e : l.toFinset = Finset.univ := Finset.ext fun i => by simp [full i]
  rw [aux l nd,e]
theorem eval_mv [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) (x : I → ℝ) (r : ℝ) :
    Augment.Eigen l A r x ↔ A *ᵥ x = r • x := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  unfold Augment.mv
  rw [total_sum l nd full]
  rfl
theorem sym_eq (A : Matrix I I ℝ) : A.IsSymm ↔ Augment.GraphSym A := by
  constructor
  · exact fun h i j => h.apply j i
  · intro h
    exact Matrix.ext (fun i j => h j i)
theorem spectral (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I ℝ) (h : Augment.GraphSym A) : SpectralCover l A := by
  letI : Fintype I := ⟨l.toFinset,fun i => List.mem_toFinset.mpr (full i)⟩
  intro z nz
  obtain ⟨r,x,hx,hz⟩ := NG.Real.cover (Matrix.of A) ((sym_eq _).mpr h) z nz
  refine ⟨r,x,(eval_mv l nd full (Matrix.of A) x r).mpr hx,?_⟩
  rw [total_sum l nd full]
  exact hz
theorem background (coords : ∀ {J : Type} [DecidableEq J] (l : List J),
    l.Nodup → (∀ i, i ∈ l) → Coordinates l ℝ) : Background ℝ :=
  ⟨fun l nd full => spectral l nd full, coords⟩
theorem roots [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) (r : ℝ) :
    Root l A r ↔ r ∈ A.charpoly.roots.toFinset := by
  rw [NG.Real.root_iff]
  constructor
  · rintro ⟨x,hx,i,hi⟩
    exact ⟨x,fun h => hi (congrFun h i),(eval_mv l nd full A x r).mp hx⟩
  · rintro ⟨x,hn,hx⟩
    refine ⟨x,(eval_mv l nd full A x r).mpr hx,?_⟩
    by_contra no
    exact hn (funext fun i => Classical.byContradiction fun ne => no ⟨i,ne⟩)
theorem counts [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) : Counts l A A.charpoly.roots.toFinset.card := by
  let s := A.charpoly.roots.toFinset
  let f := s.equivFin.symm
  let g : ℕ → ℝ := fun i => if h : i < s.card then (f ⟨i,h⟩).val else 0
  refine ⟨g,?_,?_⟩
  · intro i hi j hj ne eq
    dsimp only [g] at eq
    rw [dif_pos hi,dif_pos hj] at eq
    exact ne (congrArg Fin.val (f.injective (Subtype.ext eq)))
  · intro r
    rw [roots l nd full]
    constructor
    · intro hr
      obtain ⟨i,e⟩ := f.surjective ⟨r,hr⟩
      exact ⟨i.val,i.isLt,by dsimp only [g]; rw [dif_pos i.isLt]; exact congrArg Subtype.val e⟩
    · rintro ⟨i,hi,rfl⟩
      dsimp only [g]
      rw [dif_pos hi]
      exact (f ⟨i,hi⟩).property
theorem root_number [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) :
    rootNumber l A = A.charpoly.roots.toFinset.card :=
  rootNumber_eq _ _ _ (counts l nd full A)
end
end NG.Bridge
namespace NG.Bridge
open Augment NG.Release
noncomputable section
variable {n : ℕ}
def S {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)}
noncomputable def q {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ A ∈ S G, A.charpoly.roots.toFinset.card = k}
theorem least_eq (p : ℕ → Prop) : leastCost p = sInf {k | p k} := by
  classical
  by_cases h : ∃ k, p k
  · have he : {k | p k}.Nonempty := h
    exact leastCost_of_min p _ (Nat.sInf_mem he)
      (fun _ hb => Nat.sInf_le (s := {k | p k}) hb)
  · have e : {k | p k} = (∅ : Set ℕ) := Set.eq_empty_of_forall_notMem
      (fun i hi => h ⟨i,hi⟩)
    unfold leastCost
    rw [dif_neg h,e,Nat.sInf_empty]
theorem q_eq (G : SimpleGraph (Fin n)) :
    Combined.q ℝ G.Adj = q G := by
  unfold Combined.q q
  rw [least_eq]
  apply congrArg sInf
  apply Set.ext
  intro d
  let l := List.finRange n
  have nd : l.Nodup := List.nodup_finRange n
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  constructor
  · rintro ⟨A,⟨h,hp⟩,hc⟩
    let M := Matrix.of A
    exact ⟨M,⟨(sym_eq M).mpr h,hp⟩,
      counts_unique l A _ _ (counts l nd full M) hc⟩
  · rintro ⟨A,⟨h,hp⟩,rfl⟩
    exact ⟨A,⟨(sym_eq A).mp h,hp⟩,counts l nd full A⟩
def Charts : Prop := ∀ {J : Type} [DecidableEq J] (l : List J),
  l.Nodup → (∀ i, i ∈ l) → Coordinates l ℝ
theorem real_sum (charts : Charts) (cycles : Combined.One.CycleInput ℝ)
    (base : Combined.One.BaseInput ℝ) (G : SimpleGraph (Fin n)) (hn : 6 ≤ n) :
    q G + q Gᶜ ≤ n + 2 := by
  rw [← q_eq,← q_eq]
  have comp : Gᶜ.Adj = SixBase.Complement G.Adj := by
    funext i j
    exact propext (G.compl_adj i j)
  rw [comp]
  exact Combined.One.q_sum (background charts) cycles base hn G.Adj
    (fun _ _ e => e.symm) (fun i => G.loopless.irrefl i)
end
end NG.Bridge
end
section
open Filter Topology
namespace NG.RealJet
variable {ι : Type} [Fintype ι]
def strict (f d : (ι → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ L : (ι → ℝ) →L[ℝ] ℝ, (∀ x, L x = d x) ∧ HasStrictFDerivAt f L 0
variable {f g df dg : (ι → ℝ) → ℝ}
theorem strict_const (c : ℝ) :
    strict (ι := ι) (fun _ => c) (fun _ => 0) :=
  ⟨continuous_const, 0, fun _ => rfl, hasStrictFDerivAt_const c 0⟩
theorem strict_add (hf : strict f df) (hg : strict g dg) :
    strict (fun x => f x + g x) (fun h => df h + dg h) := by
  obtain ⟨cf, L, eL, hL⟩ := hf
  obtain ⟨cg, M, eM, hM⟩ := hg
  refine ⟨cf.add cg, L + M, ?_, hL.add hM⟩
  intro h
  change L h + M h = df h + dg h
  rw [eL, eM]
theorem strict_mul (hf : strict f df) (hg : strict g dg) :
    strict (fun x => f x * g x) (fun h => df h * g 0 + f 0 * dg h) := by
  obtain ⟨cf, L, eL, hL⟩ := hf
  obtain ⟨cg, M, eM, hM⟩ := hg
  refine ⟨cf.mul cg, f 0 • M + g 0 • L, ?_, hL.mul hM⟩
  intro h
  change f 0 * M h + g 0 * L h = df h * g 0 + f 0 * dg h
  rw [eL, eM, add_comm, mul_comm (g 0) (df h)]
theorem linear_zero (hf : ∀ x (c : ℝ) y, f (x + c • y) = f x + c * f y) :
    f 0 = 0 := by
  have h : f 0 = f 0 + f 0 := by
    simpa only [one_smul, add_zero, one_mul] using hf 0 1 0
  exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
theorem strict_linear (hf : ∀ x (c : ℝ) y, f (x + c • y) = f x + c * f y) :
    strict f f := by
  let A : (ι → ℝ) →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := by
      intro x y
      simpa only [one_smul, one_mul] using hf x 1 y
    map_smul' := by
      intro c x
      change f (c • x) = c * f x
      simpa only [linear_zero hf, zero_add] using hf 0 c x
  }
  let L : (ι → ℝ) →L[ℝ] ℝ := A.toContinuousLinearMap
  exact ⟨L.continuous, L, fun _ => rfl, L.hasStrictFDerivAt⟩
theorem strict_reciprocal (hf : strict f df) (h0 : f 0 = 0) :
    strict (fun x => (1 + f x * f x)⁻¹) (fun _ => 0) := by
  let u : (ι → ℝ) → ℝ := fun x => 1 + f x * f x
  have hu : strict u (fun _ => 0) := by
    simpa only [u, h0, zero_mul, mul_zero, add_zero] using
      strict_add (strict_const (ι := ι) 1) (strict_mul hf hf)
  have nz : ∀ x, u x ≠ 0 := fun x =>
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg (f x))).ne'
  obtain ⟨cu, L, eL, hL⟩ := hu
  have hinv := (hasStrictFDerivAt_inv' (𝕜 := ℝ) (nz 0)).comp (0 : ι → ℝ) hL
  refine ⟨cu.inv₀ nz, _, ?_, hinv⟩
  intro h
  simp only [ContinuousLinearMap.comp_apply, eL, map_zero]
theorem reciprocal (hf : ∀ x (c : ℝ) y, f (x + c • y) = f x + c * f y) :
    ∃ g : (ι → ℝ) → ℝ, (∀ x, g x * (1 + f x * f x) = 1) ∧ strict g (fun _ => 0) := by
  refine ⟨fun x => (1 + f x * f x)⁻¹, ?_, strict_reciprocal (strict_linear hf) (linear_zero hf)⟩
  intro x
  exact inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg (f x))).ne'
theorem approximation (B D : (ι → ℝ) → (ι → ℝ))
    (jets : ∀ i, strict (fun x => B x i) (fun h => D h i))
    {p : Set (ι → ℝ)} (hp : p ∈ 𝓝 (0 : ι → ℝ)) :
    ∃ r : ℝ, ¬ r ≤ 0 ∧ (∀ x, ‖x‖ ≤ r → x ∈ p) ∧
      ∀ x h, ‖x‖ ≤ r → ‖x + h‖ ≤ r →
        let z := ‖B (x + h) + -(B x + D h)‖
        z + z + z ≤ ‖h‖ := by
  have pos : (0 : ℝ) < 1 / 3 := by norm_num
  let good : Set ((ι → ℝ) × (ι → ℝ)) :=
    {y | ∀ i, ‖B y.1 i - B y.2 i - D (y.1 - y.2) i‖ ≤ (1 / 3 : ℝ) * ‖y.1 - y.2‖}
  have hg : good ∈ 𝓝 (0 : (ι → ℝ) × (ι → ℝ)) := by
    change ∀ᶠ y in 𝓝 ((0 : ι → ℝ), (0 : ι → ℝ)),
      ∀ i, ‖B y.1 i - B y.2 i - D (y.1 - y.2) i‖ ≤ (1 / 3 : ℝ) * ‖y.1 - y.2‖
    rw [Filter.eventually_all]
    intro i
    obtain ⟨_, L, eL, hL⟩ := jets i
    apply (hL.isLittleO.def pos).mono
    intro y hy
    change ‖B y.1 i - B y.2 i - L (y.1 - y.2)‖ ≤ (1 / 3 : ℝ) * ‖y.1 - y.2‖ at hy
    rw [eL] at hy
    exact hy
  obtain ⟨a, ha, inP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  obtain ⟨b, hb, inG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  refine ⟨min a b, not_le.mpr (lt_min ha hb), ?_, ?_⟩
  · intro x hx
    apply inP
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans (min_le_left a b)
  · intro x h hx hxh
    have pair : (x+h, x) ∈ Metric.closedBall (0 : (ι → ℝ) × (ι → ℝ)) b := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hxh.trans (min_le_right a b)) (hx.trans (min_le_right a b))
    have bound : ∀ i, ‖B (x+h) i - B x i - D ((x+h)-x) i‖ ≤
        (1 / 3 : ℝ) * ‖(x+h)-x‖ := inG pair
    simp only [add_sub_cancel_left] at bound
    have small : ‖B (x+h) + -(B x + D h)‖ ≤ (1 / 3 : ℝ) * ‖h‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg pos.le (norm_nonneg h))).mpr
      intro i
      change ‖B (x+h) i + -(B x i + D h i)‖ ≤ (1 / 3 : ℝ) * ‖h‖
      rw [← sub_eq_add_neg, sub_add_eq_sub_sub]
      exact bound i
    change ‖B (x+h) + -(B x + D h)‖ + ‖B (x+h) + -(B x + D h)‖ +
      ‖B (x+h) + -(B x + D h)‖ ≤ ‖h‖
    linarith only [small]
end NG.RealJet
end
section
open Filter Topology
namespace NG.Finite
open Augment NG.Local NG.RealJet
theorem realRadii : Radii ℝ where
  refl := fun _ => le_rfl
  trans := fun h k => h.trans k
  assoc := add_assoc
  comm := add_comm
  add0 := add_zero
  mono := fun _ h => add_le_add h le_rfl
  cancel := fun _ h => le_of_add_le_add_right h
variable {I : Type} [Fintype I]
theorem realNorm : NormLaws (fun x : I → ℝ => ‖x‖) where
  n0 := norm_zero
  pos := norm_nonneg
  sep := fun x h => norm_eq_zero.mp (le_antisymm h (norm_nonneg x))
  neg := norm_neg
  triangle := fun x y => (norm_add_le x y).trans_eq (add_comm _ _)
  cancel := add_neg_cancel
  negInj := by
    intro x y h
    simpa only [neg_neg] using congrArg (fun z : I → ℝ => -z) h
  subZero := by
    intro x y h
    rw [← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  leftzero := zero_add
  reassoc := by
    intro x y z
    rw [add_comm x y, add_assoc y x z, add_assoc y (x + z), add_neg_cancel, add_zero]
theorem realNear :
    NearLaws (0 : I → ℝ) (fun p => {x | p x} ∈ 𝓝 (0 : I → ℝ))
      (fun f : (I → ℝ) → ℝ => Continuous f) where
  top := Filter.univ_mem
  mono := by
    intro p q h imp
    apply Filter.mem_of_superset h
    intro x hx
    exact imp x hx
  inter := fun h k => Filter.inter_mem h k
  const := fun _ => continuous_const
  add := fun h k => h.add k
  neg := fun h => h.neg
  mul := fun h k => h.mul k
  nonzero := fun h ne => h.continuousAt.eventually_ne ne
theorem realAxis (r : ℝ) (hr : ¬ r ≤ 0) (i : I) :
    ∃ t : I → ℝ, ‖t‖ + ‖t‖ ≤ r ∧ t i ≠ 0 ∧ ∀ j, t j ≠ 0 → j = i := by
  classical
  have hp : 0 < r / 2 := half_pos (not_le.mp hr)
  refine ⟨Pi.single i (r / 2), ?_, ?_, ?_⟩
  · simpa only [Pi.norm_single, Real.norm_eq_abs, abs_of_pos hp, add_halves] using (le_refl r)
  · simpa only [Pi.single_eq_same] using hp.ne'
  · intro j hj
    by_contra ne
    exact hj (Pi.single_eq_of_ne ne _)
theorem realExtreme (B : (I → ℝ) → (I → ℝ))
    (hB : ∀ i, Continuous (fun x => B x i)) (r : ℝ) (hr : ¬ r ≤ 0) :
    Extreme (fun x : I → ℝ => ‖x‖) B r := by
  intro t
  have cb : Continuous B := continuous_pi hB
  have residual : Continuous (fun x => ‖B x + -t‖) :=
    (cb.add (continuous_const (y := -t))).norm
  have objective : Continuous (fun x => ‖B x + -t‖ + ‖B x + -t‖ + ‖x‖) :=
    (residual.add residual).add continuous_norm
  have nonempty : (Metric.closedBall (0 : I → ℝ) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (not_le.mp hr).le⟩
  obtain ⟨x, hx, best⟩ := (isCompact_closedBall (0 : I → ℝ) r).exists_isMinOn
    nonempty objective.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨x, hx, ?_⟩
  intro z hz
  apply (isMinOn_iff.mp best) z
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hz
theorem euclideanReal (I : Type) [Fintype I] : Nonempty (Euclidean ℝ ℝ I) := by
  refine ⟨{
    n := fun x => ‖x‖
    order := realRadii
    norm := realNorm
    N := fun p => {x | p x} ∈ 𝓝 (0 : I → ℝ)
    C := fun f => Continuous f
    nh := realNear
    axis := realAxis
    jet := strict
    laws := ⟨strict_const, fun h k => strict_add h k, fun h k => strict_mul h k⟩
    lin := fun _ h => strict_linear h
    cont := fun _ _ h => h.1
    reciprocal := fun _ h => NG.RealJet.reciprocal h
    approx := fun B D jets p hp => approximation B D jets (p := {x | p x}) hp
    extreme := realExtreme
  }⟩
end NG.Finite
end
section
namespace NG.Bridge
open Augment NG.Release
theorem setup (I : Type) (h : ∃ l : List I, ∀ i, i ∈ l) :
    Nonempty (NG.Finite.Euclidean ℝ ℝ I) := by
  classical
  obtain ⟨l,full⟩ := h
  letI : Fintype I := ⟨l.toFinset,fun i => List.mem_toFinset.mpr (full i)⟩
  exact NG.Finite.euclideanReal I
theorem chartReal : Charts := by
  intro J di l nd full
  exact NG.Finite.coordinate setup l nd full
theorem nordhaus {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 6 ≤ n) :
    q G + q Gᶜ ≤ n + 2 :=
  real_sum chartReal (Combined.One.cycleInput (background chartReal))
    (Combined.One.sixBase (background chartReal)) G hn
theorem large : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n → q G + q Gᶜ ≤ n + 2 :=
  fun n G hn => nordhaus G (by omega)
end NG.Bridge
end
end

end LOS586

theorem OMA.solution : OMA.R_arxiv_1807_06436_R1.H2 := by
  intro n G hn
  exact LOS586.NG.Bridge.nordhaus G (by omega)
