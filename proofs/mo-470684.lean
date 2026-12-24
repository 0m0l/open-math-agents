import OMAStatements.S_mo_470684
import Mathlib

open OMA.S_mo_470684

namespace OMA.P_mo_470684

def E (G : AbGroup) := G.Carrier
instance (G : AbGroup) : AddCommGroup (E G) where
  add := G.add
  neg := G.neg
  zero := G.zero
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero a := (G.add_comm a G.zero).trans (G.zero_add a)
  neg_add_cancel a := (G.add_comm (G.neg a) a).trans (G.add_neg a)
  nsmul := fun n a => Nat.rec G.zero (fun _ b => G.add b a) n
  zsmul := @zsmulRec (E G) ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩
    (fun n a => Nat.rec G.zero (fun _ b => G.add b a) n)

section
variable {Rad : Type} {S : UltraScale Rad} (M : CompleteUltraGroup S)
  {R : Rad} (f : Ball M R → Ball M R)

def delta (x y : E M.grp) : E M.grp := x + -y
def err (x : Ball M R) : E M.grp := delta M (f x).1 x.1

theorem diff {r : Rad} {a b c : E M.grp}
    (h : M.inBall r (delta M a b)) (h' : M.inBall r (delta M b c)) :
    M.inBall r (delta M a c) := by
  have e : delta M a b + delta M b c = delta M a c := by unfold delta; abel
  exact e ▸ M.inBall_add r _ _ h h'

theorem flip {r : Rad} {a b : E M.grp} (h : M.inBall r (delta M a b)) :
    M.inBall r (delta M b a) := by
  have e : -(delta M a b) = delta M b a := by unfold delta; abel
  exact e ▸ M.inBall_neg r _ h

theorem iso (hf : IsPerturbationOfId M R f) (r : Rad) (x y : Ball M R) :
    M.inBall r (delta M (f x).1 (f y).1) ↔ M.inBall r (delta M x.1 y.1) := by
  have e : delta M (f x).1 (f y).1 =
      delta M x.1 y.1 + delta M (err M f x) (err M f y) := by unfold err delta; abel
  have e' : delta M x.1 y.1 =
      delta M (f x).1 (f y).1 + delta M (err M f y) (err M f x) := by unfold err delta; abel
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hn : ∀ n, M.inBall (S.join r (iterStep S n R)) (delta M x.1 y.1) := by
      intro n
      induction n with
      | zero => exact M.inBall_mono _ (S.le_join_right _ _) (M.inBall_add R _ _ x.2 (M.inBall_neg R _ y.2))
      | succ n ih =>
        rw [e']
        exact M.inBall_add _ _ _ (M.inBall_mono _ (S.le_join_left _ _) h)
          (M.inBall_mono _ (S.step_join_le _ _) (flip M (hf.2 _ x y ih)))
    obtain ⟨n, hn'⟩ := S.shrinking R r
    exact M.inBall_mono _ (S.join_le (S.le_refl _) hn') (hn n)
  · rw [e]
    exact M.inBall_add _ _ _ h (M.inBall_mono _ (S.step_le _) (hf.2 _ x y h))

theorem delta_cancel (a b : E M.grp) : delta M a b + b = a := by unfold delta; abel

theorem inj (hf : IsPerturbationOfId M R f) {x y : Ball M R} (h : f x = f y) : x = y := by
  have zz (a : E M.grp) : delta M a a = (0 : E M.grp) := by unfold delta; abel
  have hfxy : delta M (f x).1 (f y).1 = M.grp.zero :=
    (congrArg (fun z : Ball M R => delta M z.1 (f y).1) h).trans (zz (f y).1)
  have hh := M.separated (delta M x.1 y.1) (fun r =>
    (iso M f hf r x y).mp (hfxy.symm ▸ M.inBall_zero r))
  exact Subtype.ext ((delta_cancel M x.1 y.1).symm.trans
    ((congrArg (fun z => M.grp.add z y.1) hh).trans (M.grp.zero_add _)))

theorem contract_eq (y a b : E M.grp) :
    delta M (delta M y a) (delta M y b) = delta M b a := by unfold delta; abel

theorem fix_eq (y f x : E M.grp) :
    delta M (delta M y (delta M f x)) x + f = y := by unfold delta; abel

theorem surj (hf : IsPerturbationOfId M R f) (y : Ball M R) : ∃ x, f x = y := by
  let t : Ball M R → Ball M R := fun x => ⟨delta M y.1 (err M f x),
    M.inBall_add R _ _ y.2 (M.inBall_neg R _ (M.inBall_add R _ _ (f x).2 (M.inBall_neg R _ x.2)))⟩
  have contract (r : Rad) (a b : Ball M R) (h : M.inBall r (delta M a.1 b.1)) :
      M.inBall (S.step r) (delta M (t a).1 (t b).1) := by
    have eq : delta M (t a).1 (t b).1 = delta M (err M f b) (err M f a) := contract_eq M y.1 _ _
    rw [eq]
    exact flip M (hf.2 r a b h)
  let s : Nat → Ball M R := Nat.rec ⟨M.grp.zero, M.inBall_zero R⟩ (fun _ => t)
  have hs (n : Nat) : M.inBall (iterStep S n R) (delta M (s (n+1)).1 (s n).1) := by
    induction n with
    | zero => exact M.inBall_add R _ _ (s 1).2 (M.inBall_neg R _ (s 0).2)
    | succ n ih => exact contract _ _ _ ih
  obtain ⟨l, hl⟩ := M.complete R (fun n => (s n).1) hs
  have hzero : delta M l (s 0).1 = l := by
    change (show E M.grp from l) + -(0 : E M.grp) = l
    rw [neg_zero, add_zero]
  let x : Ball M R := ⟨l, hzero ▸ hl 0⟩
  have fix := M.separated (delta M (t x).1 x.1) (fun r => by
    obtain ⟨n, hn⟩ := S.shrinking R r
    have h := diff M (contract _ x (s n) (hl n)) (flip M (hl (n+1)))
    exact M.inBall_mono _ (S.le_trans (S.step_le _) hn) h)
  refine ⟨x, Subtype.ext ?_⟩
  change (f x).1 = y.1
  have eq : delta M (t x).1 x.1 + (show E M.grp from (f x).1) = y.1 := fix_eq M y.1 (f x).1 x.1
  rw [fix] at eq
  exact (M.grp.zero_add _).symm.trans eq

theorem open_map (hf : IsPerturbationOfId M R f) (W : Ball M R → Prop) :
    BallOpen M R W ↔ BallOpen M R (fun x => W (f x)) := by
  constructor
  · intro h x hx
    obtain ⟨r, hr⟩ := h (f x) hx
    exact ⟨r, fun y hy => hr (f y) ((iso M f hf r y x).mpr hy)⟩
  · intro h x hx
    obtain ⟨a, rfl⟩ := surj M f hf x
    obtain ⟨r, hr⟩ := h a hx
    refine ⟨r, fun y hy => ?_⟩
    obtain ⟨b, rfl⟩ := surj M f hf y
    exact hr b ((iso M f hf r b a).mp hy)

end

theorem union_open (G : TopAbGroup) (P : G.grp.Carrier → Prop)
    (h : ∀ x, P x → ∃ V, G.IsOpen V ∧ V x ∧ ∀ y, V y → P y) : G.IsOpen P := by
  have eq : P = fun x => ∃ V, (G.IsOpen V ∧ ∀ y, V y → P y) ∧ V x := by
    funext x
    exact propext ⟨fun hx => by obtain ⟨V, a, b, c⟩ := h x hx; exact ⟨V, ⟨a,c⟩, b⟩,
      fun ⟨_, ⟨_, c⟩, b⟩ => c x b⟩
  rw [eq]
  exact G.isOpen_sUnion _ (fun _ hV => hV.1)

theorem near_zero (G : TopAbGroup) (H : G.grp.Carrier → Prop) (hH : IsSubgroup G.grp H) :
    G.IsOpen H ↔ ∃ V, G.IsOpen V ∧ V G.grp.zero ∧ ∀ x, V x → H x := by
  refine ⟨fun h => ⟨H,h,hH.1,fun _ h => h⟩, fun ⟨V,hV,h0,hsub⟩ => union_open G H ?_⟩
  intro (x : E G.grp) hx
  refine ⟨fun (y : E G.grp) => V (-x + y), G.isOpen_translate _ _ hV, ?_, ?_⟩
  · change V (-x + x)
    exact (neg_add_cancel x).symm ▸ (show V (0 : E G.grp) from h0)
  · intro y hy
    change V (-x + (show E G.grp from y)) at hy
    have eq : x + (-x + (show E G.grp from y)) = y := by abel
    exact eq ▸ hH.2.1 _ _ hx (hsub _ hy)

theorem shift_back (G : AbGroup) (x y : E G) : -(-x + y) + y = x := by abel

theorem closed (G : TopAbGroup) (H : G.grp.Carrier → Prop) (hH : IsSubgroup G.grp H)
    (h : G.IsOpen H) : IsClosed G H := by
  apply union_open
  intro (x : E G.grp) hx
  refine ⟨fun (y : E G.grp) => H (-x + y), G.isOpen_translate _ _ h, ?_, ?_⟩
  · change H (-x + x)
    exact (neg_add_cancel x).symm ▸ (show H (0 : E G.grp) from hH.1)
  · intro y hy hy'
    change H (-x + (show E G.grp from y)) at hy
    have eq := shift_back G.grp x y
    exact hx (eq ▸ hH.2.1 _ _ (hH.2.2 _ hy) hy')

theorem preimage (A J : TopAbGroup) (i : A.grp.Carrier → J.grp.Carrier)
    (H : J.grp.Carrier → Prop) (hi : IsContinuousHom A J i) (hH : IsSubgroup J.grp H)
    (ho : J.IsOpen H) : IsSubgroup A.grp (fun a => H (i a)) ∧
      A.IsOpen (fun a => H (i a)) ∧ IsClosed A (fun a => H (i a)) := by
  have self_zero (x : E J.grp) (h : x + x = x) : x = 0 :=
    add_left_cancel (h.trans (add_zero x).symm)
  have z : i A.grp.zero = J.grp.zero := self_zero (i A.grp.zero)
    ((hi.1 _ _).symm.trans (congrArg i (A.grp.zero_add _)))
  have neg_eq (x y : E J.grp) (h : x + y = 0) : y = -x :=
    add_left_cancel (h.trans (add_neg_cancel x).symm)
  have n (x : A.grp.Carrier) : i (A.grp.neg x) = J.grp.neg (i x) :=
    neg_eq (i x) (i (A.grp.neg x))
      ((hi.1 _ _).symm.trans ((congrArg i (A.grp.add_neg x)).trans z))
  refine ⟨⟨?_, ?_, ?_⟩, hi.2 _ ho, hi.2 _ (closed J H hH ho)⟩
  · change H (i A.grp.zero)
    rw [z]
    exact hH.1
  · intro x y hx hy
    change H (i (A.grp.add x y))
    rw [hi.1]
    exact hH.2.1 _ _ hx hy
  · intro x hx
    change H (i (A.grp.neg x))
    rw [n]
    exact hH.2.2 _ hx

theorem series_cover (r : Nat) :
    (∀ k : Int, BallOpen psUltraGroup r (fun x => x.1 r = k)) ∧
    (∀ k : Int, ∃ x : Ball psUltraGroup r, x.1 r = k) ∧
    (∀ k1 k2 : Int, k1 ≠ k2 → ∀ x : Ball psUltraGroup r, ¬ (x.1 r = k1 ∧ x.1 r = k2)) ∧
    (¬ ∃ L : List Int, ∀ x : Ball psUltraGroup r, ∃ k, k ∈ L ∧ x.1 r = k) := by
  have hit (k : Int) : ∃ x : Ball psUltraGroup r, x.1 r = k := by
    refine ⟨⟨fun j => if j = r then k else 0, fun j hj => if_neg (Nat.ne_of_lt hj)⟩, if_pos rfl⟩
  refine ⟨?_, hit, fun _ _ h _ ⟨h1,h2⟩ => h (h1.symm.trans h2), ?_⟩
  · intro k x hx
    refine ⟨r+1, fun y hy => ?_⟩
    have eq : y.1 r + -(x.1 r) = 0 := hy r (Nat.lt_succ_self r)
    omega
  · rintro ⟨L, hL⟩
    have bound (L : List Int) : ∃ b : Int, ∀ k ∈ L, k < b := by
      induction L with
      | nil => exact ⟨0, by simp⟩
      | cons a L ih =>
        obtain ⟨b,hb⟩ := ih
        refine ⟨max (a+1) b, fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact lt_of_lt_of_le (by omega) (le_max_left _ _)
        · exact lt_of_lt_of_le (hb _ hk) (le_max_right _ _)
    obtain ⟨b,hb⟩ := bound L
    obtain ⟨x,hx⟩ := hit b
    obtain ⟨k,hk,he⟩ := hL x
    have hkb : k = b := he.symm.trans hx
    exact (ne_of_lt (hb k hk)) hkb

theorem quad : IsPerturbationOfId psUltraGroup 1 psQuadPerturb := by
  refine ⟨funext (fun k => ?_), fun r x y h k hk => ?_⟩
  · change 0 + intSum (fun _ => 0 * 0) k = 0
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [intSum]
      simpa using ih
  change k < r + 1 at hk
  have eq (j : Nat) (hj : j < r) : x.1 j = y.1 j := by
    have he : x.1 j + -(y.1 j) = 0 := h j hj
    omega
  have ez (z : Ball psUltraGroup 1) : z.1 0 = 0 := z.2 0 Nat.zero_lt_one
  have term (i : Nat) (hi : i ≤ k) : x.1 i * x.1 (k-i) = y.1 i * y.1 (k-i) := by
    by_cases h0 : i = 0
    · simp [h0, ez]
    by_cases h1 : k-i = 0
    · simp [h1, ez]
    rw [eq i (by omega), eq (k-i) (by omega)]
  have sumEq (m : Nat) (hm : m ≤ k) :
      intSum (fun i => x.1 i * x.1 (k-i)) m = intSum (fun i => y.1 i * y.1 (k-i)) m := by
    induction m with
    | zero => exact term 0 (Nat.zero_le _)
    | succ j ih => rw [intSum, intSum, ih (by omega), term _ hm]
  change ((x.1 k + psMul x.1 x.1 k) + -(x.1 k)) +
    -((y.1 k + psMul y.1 y.1 k) + -(y.1 k)) = 0
  have he : psMul x.1 x.1 k = psMul y.1 y.1 k := sumEq k (Nat.le_refl _)
  omega

theorem nonlin : ∃ x y : Ball psUltraGroup 1,
    (psQuadPerturb ⟨psAbGroup.add x.1 y.1, psUltraGroup.inBall_add 1 x.1 y.1 x.2 y.2⟩).1 ≠
    psAbGroup.add (psQuadPerturb x).1 (psQuadPerturb y).1 := by
  let x : Ball psUltraGroup 1 := ⟨fun n => if n = 1 then 1 else 0,
    fun n hn => by have hn0 : n = 0 := by omega
                   exact if_neg (by omega)⟩
  exact ⟨x,x, fun h => (by decide : (4 : Int) ≠ 2) (congrFun h 2)⟩

end OMA.P_mo_470684

open OMA.P_mo_470684

theorem OMA.solution : type_of% @OMA.S_mo_470684.main := by
  refine ⟨fun _ _ M _ f h => ⟨iso M f h, fun _ _ => inj M f h, surj M f h, open_map M f h⟩,
    ⟨near_zero, closed, preimage⟩, ?_, series_cover, quad, nonlin⟩
  intro G Rad S M R r hr C A0 hA
  have restrict_open (W : Ball M r → Prop) (hW : BallOpen M r W) :
      BallOpen M R (fun z => ∃ hz : M.inBall r z.1, W ⟨z.1,hz⟩) := by
    rintro z ⟨hz,hzW⟩
    obtain ⟨e,he⟩ := hW ⟨z.1,hz⟩ hzW

    obtain ⟨n, hn⟩ := S.shrinking e r
    have bound (k : Nat) : S.le (iterStep S k e) e := by
      induction k with
      | zero => exact S.le_refl _
      | succ k ih => exact S.le_trans (S.step_le _) ih
    refine ⟨iterStep S n e, fun y hy => ?_⟩
    have eq : delta M y.1 z.1 + (show E M.grp from z.1) = y.1 := delta_cancel M y.1 z.1
    have hy' : M.inBall r y.1 :=
      eq ▸ M.inBall_add r _ _ (M.inBall_mono _ hn hy) hz
    exact ⟨hy', he ⟨y.1,hy'⟩ (M.inBall_mono _ (bound n) hy)⟩
  have allOpen : BallOpen M R (fun z => M.inBall r z.1) := by
    have eq : (fun z : Ball M R => M.inBall r z.1) =
        (fun z => ∃ hz : M.inBall r z.1, True) := by
      funext z
      exact propext ⟨fun h => ⟨h,trivial⟩, fun h => h.1⟩
    rw [eq]
    exact restrict_open (fun _ => True) (fun _ _ => ⟨r, fun _ _ => trivial⟩)
  have ho : G.IsOpen A0 := C.cont_toBall _ allOpen
  refine ⟨⟨ho,closed G A0 hA ho⟩, ?_⟩
  intro ψ hm _ hp
  let q (x : Ball M r) : Ball M r := ⟨(C.toBall (ψ x) (hm x).1).1, (hm x).2⟩
  let j (z : Ball M r) : Ball M R := ⟨z.1,M.inBall_mono _ hr z.2⟩
  have hq : IsPerturbationOfId M r q := hp
  have j_q (x : Ball M r) : j (q x) = C.toBall (ψ x) (hm x).1 := Subtype.ext rfl
  have recover (x : Ball M r) : C.ofBall (j (q x)) = ψ x := by rw [j_q, C.left_inv]
  refine ⟨fun x y h => inj M q hq (Subtype.ext (congrArg
    (fun g : {a // C.U a} => (C.toBall g.1 g.2).1)
    (Subtype.ext h : (⟨ψ x,(hm x).1⟩ : {a // C.U a}) = ⟨ψ y,(hm y).1⟩))), ?_, ?_, ?_⟩
  · rintro g ⟨hg,hgr⟩
    obtain ⟨x,hx⟩ := surj M q hq ⟨(C.toBall g hg).1,hgr⟩
    refine ⟨x, ?_⟩
    rw [← recover, hx]
    exact C.left_inv _ _
  · intro V hV
    have h := C.cont_ofBall V hV
    have h' : BallOpen M r (fun z => V (C.ofBall (j z))) := by
      intro x hx
      obtain ⟨e,he⟩ := h (j x) hx
      exact ⟨e,fun y hy => he (j y) hy⟩
    simpa only [recover] using (open_map M q hq _).mp h'
  · intro W hW
    let Z (z : Ball M r) := ∃ x, q x = z ∧ W x
    have eq : (fun x => Z (q x)) = W := by
      funext x
      exact propext ⟨fun ⟨y,hy,hw⟩ => inj M q hq hy ▸ hw, fun h => ⟨x,rfl,h⟩⟩
    have hZ := (open_map M q hq Z).mpr (eq.symm ▸ hW)
    have e : (fun g => ∃ x, ψ x = g ∧ W x) =
        (fun g => ∃ hg : C.U g, ∃ hz : M.inBall r (C.toBall g hg).1,
          Z ⟨(C.toBall g hg).1,hz⟩) := by
      funext g
      apply propext
      constructor
      · rintro ⟨x,rfl,hx⟩
        exact ⟨(hm x).1,(hm x).2,x,rfl,hx⟩
      · rintro ⟨hg,hz,x,hx,hw⟩
        refine ⟨x,?_,hw⟩
        rw [← recover, hx]
        exact C.left_inv _ _
    rw [e]
    exact C.cont_toBall _ (restrict_open Z hZ)
