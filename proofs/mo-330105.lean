import OMAStatements.S_mo_330105
import Mathlib
-- Credit: @pankajarm

namespace OMA.X148w6B
open OMA.S_mo_330105

def CAx (C : ChainData) : Prop :=
  (∀ n (x y z : C.obj n), C.add n (C.add n x y) z = C.add n x (C.add n y z)) ∧
  (∀ n (x : C.obj n), C.add n (C.zero n) x = x) ∧
  (∀ n (x : C.obj n), C.add n (C.neg n x) x = C.zero n) ∧
  (∀ n (x y : C.obj n), C.add n x y = C.add n y x) ∧
  (∀ n (x y : C.obj (n + 1)), C.d n (C.add (n + 1) x y) = C.add n (C.d n x) (C.d n y))

def HAx (C D : ChainData) (f : ∀ n, C.obj n → D.obj n) : Prop :=
  (∀ n (x y : C.obj n), f n (C.add n x y) = D.add n (f n x) (f n y)) ∧
  (∀ n (x : C.obj (n + 1)), f n (C.d n x) = D.d n (f (n + 1) x))

def SAx (C : ChainData) (P : ∀ n, C.obj n → Prop) : Prop :=
  (∀ n (x y : C.obj n), P n x → P n y → P n (C.add n x y)) ∧
  (∀ n (x : C.obj n), P n x → P n (C.neg n x))

noncomputable def grpC (C : ChainData) (h : CAx C) (n : Int) : AddCommGroup (C.obj n) :=
  { @AddGroup.ofLeftAxioms (C.obj n) ⟨C.add n⟩ ⟨C.neg n⟩ ⟨C.zero n⟩ (h.1 n) (h.2.1 n) (h.2.2.1 n)
    with add_comm := h.2.2.2.1 n }

def injpart (C D : ChainData) (P : ∀ n, C.obj n → Prop) (Q : ∀ n, D.obj n → Prop)
    (f : ∀ n, C.obj n → D.obj n) (n : Int) : Prop :=
  ∀ z : C.obj n, P n z → C.d (n - 1) (castChain C (by omega) z) = C.zero (n - 1) →
    (∃ y : D.obj (n + 1), Q (n + 1) y ∧ D.d n y = f n z) →
    ∃ u : C.obj (n + 1), P (n + 1) u ∧ C.d n u = z

def surjpart (C D : ChainData) (P : ∀ n, C.obj n → Prop) (Q : ∀ n, D.obj n → Prop)
    (f : ∀ n, C.obj n → D.obj n) (n : Int) : Prop :=
  ∀ w : D.obj n, Q n w → D.d (n - 1) (castChain D (by omega) w) = D.zero (n - 1) →
    ∃ z : C.obj n, P n z ∧ C.d (n - 1) (castChain C (by omega) z) = C.zero (n - 1) ∧
      ∃ y : D.obj (n + 1), Q (n + 1) y ∧ D.add n (f n z) (D.neg n w) = D.d n y

def RA (C D : ChainData) (P : ∀ n, C.obj n → Prop) (Q : ∀ n, D.obj n → Prop)
    (f : ∀ n, C.obj n → D.obj n) (n : Int) : Prop :=
  ∀ m : C.obj (n + 1), P (n + 1) m → C.d n m = C.zero n →
    ∀ x : D.obj (n + 1 + 1), Q (n + 1 + 1) x → D.d (n + 1) x = f (n + 1) m →
    ∃ m' : C.obj (n + 1 + 1), P (n + 1 + 1) m' ∧ ∃ x' : D.obj (n + 1 + 1 + 1),
      Q (n + 1 + 1 + 1) x' ∧ C.d (n + 1) m' = m ∧
      D.d (n + 1 + 1) x' = D.add (n + 1 + 1) (f (n + 1 + 1) m') (D.neg (n + 1 + 1) x)

theorem cyc_gen (C : ChainData) {j k m : Int} (hj : j = k) (hm : m = k + 1) (h : m = j + 1)
    (x : C.obj m) :
    C.d j (castChain C h x) = C.zero j ↔ C.d k (castChain C hm x) = C.zero k := by
  subst hj; rfl

theorem cyc1 (C : ChainData) (n : Int) (h : n + 1 = n + 1 - 1 + 1) (x : C.obj (n + 1)) :
    C.d (n + 1 - 1) (castChain C h x) = C.zero (n + 1 - 1) ↔ C.d n x = C.zero n :=
  cyc_gen C (by omega) rfl h x

theorem lemmaA (C D : ChainData) (P : ∀ n, C.obj n → Prop) (Q : ∀ n, D.obj n → Prop)
    (f : ∀ n, C.obj n → D.obj n) (hC : CAx C) (hD : CAx D) (hf : HAx C D f)
    (hP : SAx C P) (hQ : SAx D Q) (hPQ : ∀ n x, P n x → Q n (f n x)) (hP0 : ∀ n, P n (C.zero n)) :
    (∀ n, injpart C D P Q f n ∧ surjpart C D P Q f n) ↔ ∀ n, RA C D P Q f n := by
  let _ := grpC C hC
  let _ := grpC D hD
  have cadd : ∀ n (x y : C.obj n), C.add n x y = x + y := fun _ _ _ => rfl
  have cneg : ∀ n (x : C.obj n), C.neg n x = -x := fun _ _ => rfl
  have czero : ∀ n, C.zero n = 0 := fun _ => rfl
  have dadd : ∀ n (x y : D.obj n), D.add n x y = x + y := fun _ _ _ => rfl
  have dneg : ∀ n (x : D.obj n), D.neg n x = -x := fun _ _ => rfl
  have dzero : ∀ n, D.zero n = 0 := fun _ => rfl
  let dC : ∀ n, C.obj (n + 1) →+ C.obj n := fun n => AddMonoidHom.mk' (C.d n) (hC.2.2.2.2 n)
  let dD : ∀ n, D.obj (n + 1) →+ D.obj n := fun n => AddMonoidHom.mk' (D.d n) (hD.2.2.2.2 n)
  let fF : ∀ n, C.obj n →+ D.obj n := fun n => AddMonoidHom.mk' (f n) (hf.1 n)
  have edC : ∀ n x, C.d n x = dC n x := fun _ _ => rfl
  have edD : ∀ n x, D.d n x = dD n x := fun _ _ => rfl
  have efF : ∀ n x, f n x = fF n x := fun _ _ => rfl
  have hcomm : ∀ n x, fF n (dC n x) = dD n (fF (n + 1) x) := hf.2
  have Padd : ∀ n (x y : C.obj n), P n x → P n y → P n (x + y) := hP.1
  have Pneg : ∀ n (x : C.obj n), P n x → P n (-x) := hP.2
  have Qadd : ∀ n (x y : D.obj n), Q n x → Q n y → Q n (x + y) := hQ.1
  have Qneg : ∀ n (x : D.obj n), Q n x → Q n (-x) := hQ.2
  constructor
  · intro H n m hm hdm x hx hdx
    have hdm' := (cyc1 C n (by omega) m).2 hdm
    obtain ⟨u, hu, hdu⟩ := (H (n + 1)).1 m hm hdm' ⟨x, hx, hdx⟩
    set c : D.obj (n + 1 + 1) := fF _ u + -x with hc
    have hcQ : Q _ c := Qadd _ _ _ (hPQ _ _ hu) (Qneg _ _ hx)
    have hdc : D.d (n + 1) c = D.zero (n + 1) := by
      rw [edD, hc, map_add, map_neg, ← hcomm, ← edC, hdu, ← edD, hdx, dzero, efF]
      abel
    obtain ⟨x0, hx0, hdx0, y, hy, hfy⟩ := (H (n + 1 + 1)).2 c hcQ ((cyc1 D _ (by omega) c).2 hdc)
    rw [cyc1 C] at hdx0
    refine ⟨u + -x0, Padd _ _ _ hu (Pneg _ _ hx0), -y, Qneg _ _ hy, ?_, ?_⟩
    · rw [edC, map_add, map_neg, ← edC, ← edC, hdu, hdx0, czero]; abel
    · rw [edD, map_neg, ← edD, ← hfy, dadd, dneg, dadd, dneg, efF, efF, map_add, map_neg, hc]
      abel
  · intro R
    have hinj : ∀ k, injpart C D P Q f (k + 1) := by
      intro k z hz hcyc ⟨y, hy, hdy⟩
      obtain ⟨m', hm', x', _, hdm', _⟩ := R k z hz ((cyc1 C k (by omega) z).1 hcyc) y hy hdy
      exact ⟨m', hm', hdm'⟩
    have hsurj : ∀ k, surjpart C D P Q f (k + 1 + 1) := by
      intro k w hw hcyc
      have hw' := (cyc1 D _ (by omega) w).1 hcyc
      have h0 : D.d (k + 1) w = f (k + 1) (C.zero (k + 1)) := by
        rw [hw', efF, czero, map_zero, dzero]
      obtain ⟨m', hm', x', hx', hdm', hdx'⟩ := R k (C.zero (k + 1)) (hP0 _)
        (by rw [edC, czero, map_zero]; rfl) w hw h0
      refine ⟨m', hm', (cyc1 C _ (by omega) m').2 hdm', x', hx', hdx'.symm⟩
    intro n
    constructor
    · have := hinj (n - 1); rwa [sub_add_cancel] at this
    · have := hsurj (n - 2); rwa [show n - 2 + 1 + 1 = n by omega] at this

theorem iso_iff_true (C D : ChainData) (f : ∀ n, C.obj n → D.obj n) (n : Int) :
    IsHomologyIso C D f n ↔
      (injpart C D (fun _ _ => True) (fun _ _ => True) f n ∧
        surjpart C D (fun _ _ => True) (fun _ _ => True) f n) := by
  simp [IsHomologyIso, injpart, surjpart]

theorem sum_iff (M N : MixedComplexData) (f : ∀ n, M.obj n → N.obj n) (n : Int) :
    IsCyclicSumIso M N f n ↔
      (injpart (cyclicPiChain M) (cyclicPiChain N) (HasFinSupport M) (HasFinSupport N)
        (mapCyclicPi f) n ∧
        surjpart (cyclicPiChain M) (cyclicPiChain N) (HasFinSupport M) (HasFinSupport N)
        (mapCyclicPi f) n) := Iff.rfl


noncomputable def grpM (M : MixedComplexData) (h : IsMixedComplex M) (n : Int) :
    AddCommGroup (M.obj n) :=
  { @AddGroup.ofLeftAxioms (M.obj n) ⟨M.add n⟩ ⟨M.neg n⟩ ⟨M.zero n⟩ (h.1 n) (h.2.1 n) (h.2.2.1 n)
    with add_comm := h.2.2.2.1 n }

def bb (M : MixedComplexData) {i j : Int} (h : i = j + 1) (x : M.obj i) : M.obj j :=
  M.b j (castObj M h x)

def BB (M : MixedComplexData) {i j : Int} (h : i + 1 = j) (x : M.obj i) : M.obj j :=
  castObj M h (M.B i x)

def bbBB (M : MixedComplexData) {i j : Int} (h : i = j) (x : M.obj i) : M.obj j :=
  bb M (by omega : i + 1 = j + 1) (BB M rfl x)

section casts
variable (M : MixedComplexData)

theorem cast_rfl {i : Int} (h : i = i) (x : M.obj i) : castObj M h x = x := rfl
theorem cast_cast {i j k : Int} (h1 : i = j) (h2 : j = k) (x : M.obj i) :
    castObj M h2 (castObj M h1 x) = castObj M (h1.trans h2) x := by subst h1; subst h2; rfl
theorem cast_add {i j : Int} (h : i = j) (x y : M.obj i) :
    castObj M h (M.add i x y) = M.add j (castObj M h x) (castObj M h y) := by subst h; rfl
theorem cast_neg {i j : Int} (h : i = j) (x : M.obj i) :
    castObj M h (M.neg i x) = M.neg j (castObj M h x) := by subst h; rfl
theorem cast_zero {i j : Int} (h : i = j) : castObj M h (M.zero i) = M.zero j := by subst h; rfl
theorem b_bb {j : Int} (x : M.obj (j + 1)) : M.b j x = bb M rfl x := rfl
theorem bb_cast {i k j : Int} (h1 : i = k) (h2 : k = j + 1) (x : M.obj i) :
    bb M h2 (castObj M h1 x) = bb M (h1.trans h2) x := by subst h1; rfl
theorem cast_bb {i j k : Int} (h : i = j + 1) (h' : j = k) (x : M.obj i) :
    castObj M h' (bb M h x) = bb M (by omega : i = k + 1) x := by subst h'; rfl
theorem B_BB {i : Int} (x : M.obj i) : M.B i x = BB M rfl x := rfl
theorem BB_cast {k i j : Int} (h1 : k = i) (h2 : i + 1 = j) (x : M.obj k) :
    BB M h2 (castObj M h1 x) = BB M (by omega : k + 1 = j) x := by subst h1; rfl
theorem cast_BB {i j k : Int} (h : i + 1 = j) (h' : j = k) (x : M.obj i) :
    castObj M h' (BB M h x) = BB M (h.trans h') x := by subst h'; rfl
theorem bb_BB {i k j : Int} (h' : i + 1 = k) (h : k = j + 1) (x : M.obj i) :
    bb M h (BB M h' x) = bbBB M (by omega : i = j) x := by subst h'; rfl
theorem cast_bbBB {i j k : Int} (h : i = j) (h' : j = k) (x : M.obj i) :
    castObj M h' (bbBB M h x) = bbBB M (h.trans h') x := by subst h'; rfl
theorem bbBB_cast {k i j : Int} (h1 : k = i) (h2 : i = j) (x : M.obj k) :
    bbBB M h2 (castObj M h1 x) = bbBB M (h1.trans h2) x := by subst h1; rfl

variable {M} (hM : IsMixedComplex M)
include hM

theorem bb_add {i j : Int} (h : i = j + 1) (x y : M.obj i) :
    bb M h (M.add i x y) = M.add j (bb M h x) (bb M h y) := by
  subst h; exact hM.2.2.2.2.1 j x y
theorem BB_add {i j : Int} (h : i + 1 = j) (x y : M.obj i) :
    BB M h (M.add i x y) = M.add j (BB M h x) (BB M h y) := by
  subst h; exact hM.2.2.2.2.2.1 i x y
theorem bbBB_add {i j : Int} (h : i = j) (x y : M.obj i) :
    bbBB M h (M.add i x y) = M.add j (bbBB M h x) (bbBB M h y) := by
  subst h; unfold bbBB; rw [BB_add hM, bb_add hM]
theorem bb_zero {i j : Int} (h : i = j + 1) : bb M h (M.zero i) = M.zero j := by
  let _ := grpM M hM
  have := bb_add hM h (M.zero i) (M.zero i)
  change bb M h (0 + 0) = bb M h 0 + bb M h 0 at this
  change bb M h 0 = 0
  simpa using this
theorem BB_zero {i j : Int} (h : i + 1 = j) : BB M h (M.zero i) = M.zero j := by
  let _ := grpM M hM
  have := BB_add hM h (M.zero i) (M.zero i)
  change BB M h (0 + 0) = BB M h 0 + BB M h 0 at this
  change BB M h 0 = 0
  simpa using this
theorem bbBB_zero {i j : Int} (h : i = j) : bbBB M h (M.zero i) = M.zero j := by
  subst h; unfold bbBB; rw [BB_zero hM, bb_zero hM]
theorem bb_neg {i j : Int} (h : i = j + 1) (x : M.obj i) :
    bb M h (M.neg i x) = M.neg j (bb M h x) := by
  let _ := grpM M hM
  have := bb_add hM h (M.neg i x) x
  have h0 := bb_zero hM h
  change bb M h (-x + x) = bb M h (-x) + bb M h x at this
  change bb M h 0 = 0 at h0
  change bb M h (-x) = -bb M h x
  rw [neg_add_cancel, h0] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem BB_neg {i j : Int} (h : i + 1 = j) (x : M.obj i) :
    BB M h (M.neg i x) = M.neg j (BB M h x) := by
  let _ := grpM M hM
  have := BB_add hM h (M.neg i x) x
  have h0 := BB_zero hM h
  change BB M h (-x + x) = BB M h (-x) + BB M h x at this
  change BB M h 0 = 0 at h0
  change BB M h (-x) = -BB M h x
  rw [neg_add_cancel, h0] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem bb_bb {i j k : Int} (h1 : i = j + 1) (h2 : j = k + 1) (x : M.obj i) :
    bb M h2 (bb M h1 x) = M.zero k := by
  subst h2; subst h1; exact hM.2.2.2.2.2.2.1 k x
theorem BB_BB {i j k : Int} (h1 : i + 1 = j) (h2 : j + 1 = k) (x : M.obj i) :
    BB M h2 (BB M h1 x) = M.zero k := by
  subst h2; subst h1; exact hM.2.2.2.2.2.2.2.1 i x
theorem BB_bb {i j k : Int} (h1 : i = j + 1) (h2 : j + 1 = k) (x : M.obj i) :
    BB M h2 (bb M h1 x) = M.neg k (bbBB M (by omega : i = k) x) := by
  subst h2; subst h1
  let _ := grpM M hM
  have := hM.2.2.2.2.2.2.2.2 j x
  change M.b (j + 1) (M.B (j + 1) x) + M.B j (M.b j x) = 0 at this
  change M.B j (M.b j x) = -(M.b (j + 1) (M.B (j + 1) x))
  exact eq_neg_of_add_eq_zero_right this
end casts

section maps
variable {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)

theorem f_cast {i j : Int} (h : i = j) (x : M.obj i) :
    f j (castObj M h x) = castObj N h (f i x) := by subst h; rfl

variable (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f)
include hf

theorem f_add {i : Int} (x y : M.obj i) : f i (M.add i x y) = N.add i (f i x) (f i y) :=
  hf.1 i x y
theorem f_bb {i j : Int} (h : i = j + 1) (x : M.obj i) : f j (bb M h x) = bb N h (f i x) := by
  subst h; exact hf.2.1 j x
theorem f_BB {i j : Int} (h : i + 1 = j) (x : M.obj i) : f j (BB M h x) = BB N h (f i x) := by
  subst h; exact hf.2.2 i x
theorem f_bbBB {i j : Int} (h : i = j) (x : M.obj i) :
    f j (bbBB M h x) = bbBB N h (f i x) := by
  subst h; unfold bbBB; rw [f_bb f hf, f_BB f hf]
include hM hN
theorem f_zero (i : Int) : f i (M.zero i) = N.zero i := by
  let _ := grpM M hM
  let _ := grpM N hN
  have := f_add f hf (M.zero i) (M.zero i)
  change f i (0 + 0) = f i 0 + f i 0 at this
  change f i 0 = 0
  simpa using this
theorem f_neg {i : Int} (x : M.obj i) : f i (M.neg i x) = N.neg i (f i x) := by
  let _ := grpM M hM
  let _ := grpM N hN
  have := f_add f hf (M.neg i x) x
  have h0 := f_zero f hM hN hf i
  change f i (-x + x) = f i (-x) + f i x at this
  change f i 0 = 0 at h0
  change f i (-x) = -f i x
  rw [neg_add_cancel, h0] at this
  exact eq_neg_of_add_eq_zero_left this.symm
end maps


section pi
variable {M : MixedComplexData} (hM : IsMixedComplex M)
include hM

theorem CAx_pi : CAx (cyclicPiChain M) := by
  refine ⟨fun n x y z => funext fun p => hM.1 _ _ _ _, fun n x => funext fun p => hM.2.1 _ _,
    fun n x => funext fun p => hM.2.2.1 _ _, fun n x y => funext fun p => hM.2.2.2.1 _ _ _, ?_⟩
  intro n x y
  funext p
  simp only [cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast, cast_bb,
    B_BB, BB_cast, cast_BB, bb_add hM, BB_add hM]
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  simp only [ea]
  abel

theorem DD_pi (n : Int) (z : (cyclicPiChain M).obj (n + 1 + 1)) :
    cyclicPiDiff M n (cyclicPiDiff M (n + 1) z) = (cyclicPiChain M).zero n := by
  funext p
  simp only [cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast, cast_bb,
    B_BB, BB_cast, cast_BB, bb_add hM, BB_add hM, bb_bb hM, BB_BB hM, BB_bb hM, bb_BB,
    cast_bbBB, bbBB_cast, cast_neg, cast_zero]
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have en : ∀ j (x : M.obj j), M.neg j x = -x := fun _ _ => rfl
  have ez : ∀ j, M.zero j = 0 := fun _ => rfl
  simp only [ea, en, ez]
  abel

end pi


def Ich (M : MixedComplexData) {k n : Int} (h : k = n) (x : M.obj k) : (cyclicPiChain M).obj n :=
  fun p => match p with
    | 0 => castObj M (by omega) x
    | _ + 1 => M.zero _

def Sch (M : MixedComplexData) {n m : Int} (h : m = n - 2) (z : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).obj m :=
  fun p => castObj M (by omega) (z (p + 1))

def Tch (M : MixedComplexData) {n m : Int} (h : n = m + 2) (v : (cyclicPiChain M).obj m) :
    (cyclicPiChain M).obj n :=
  fun p => match p with
    | 0 => M.zero _
    | q + 1 => castObj M (by omega) (v q)

theorem cast_inj (M : MixedComplexData) {i j : Int} (h : i = j) (x y : M.obj i)
    (e : castObj M h x = castObj M h y) : x = y := by subst h; exact e

theorem I_inj (M : MixedComplexData) {k n : Int} (h : k = n) (x y : M.obj k)
    (e : Ich M h x = Ich M h y) : x = y := cast_inj M _ x y (congrFun e 0)

theorem I_cast (M : MixedComplexData) {k k' n : Int} (h : k' = n) (h' : k = k') (h'' : k = n)
    (x : M.obj k) : Ich M h (castObj M h' x) = Ich M h'' x := by subst h'; rfl

section pi2
variable {M : MixedComplexData} (hM : IsMixedComplex M)
include hM

theorem DS (a c : Int) (h1 : c + 1 = a + 1 - 2) (h2 : c = a - 2) (z : (cyclicPiChain M).obj (a + 1)) :
    cyclicPiDiff M c (Sch M h1 z) = Sch M h2 (cyclicPiDiff M a z) := by
  funext p
  simp only [Sch, cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast, cast_bb,
    B_BB, BB_cast, cast_BB]

theorem DT (a c : Int) (h1 : a + 1 = c + 1 + 2) (h2 : a = c + 2) (v : (cyclicPiChain M).obj (c + 1)) :
    cyclicPiDiff M a (Tch M h1 v) = (cyclicPiChain M).add a (Tch M h2 (cyclicPiDiff M c v))
      (Ich M rfl (BB M (by omega) (v 0))) := by
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have ez : ∀ j, M.zero j = 0 := fun _ => rfl
  funext p
  cases p with
  | zero =>
    simp only [Tch, Ich, cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast,
      cast_bb, B_BB, BB_cast, cast_BB, cast_zero, bb_zero hM, BB_zero hM]
  | succ q =>
    simp only [Tch, Ich, cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast,
      cast_bb, B_BB, BB_cast, cast_BB, cast_zero, bb_zero hM, BB_zero hM]
    simp only [ea, ez, add_zero]

theorem DI (k a : Int) (h : k = a + 1) (x : M.obj k) :
    cyclicPiDiff M a (Ich M h x) = Ich M rfl (bb M h x) := by
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have ez : ∀ j, M.zero j = 0 := fun _ => rfl
  funext p
  cases p with
  | zero =>
    simp only [Tch, Ich, cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast,
      cast_bb, B_BB, BB_cast, cast_BB, cast_zero, bb_zero hM, BB_zero hM]
    simp only [ea, ez, add_zero]
  | succ q =>
    simp only [Tch, Ich, cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast,
      cast_bb, B_BB, BB_cast, cast_BB, cast_zero, bb_zero hM, BB_zero hM]
    simp only [ea, ez, add_zero]

theorem decomp (n m : Int) (h1 : n = m + 2) (h2 : m = n - 2) (h0 : n - 2 * ((0 : Nat) : Int) = n)
    (z : (cyclicPiChain M).obj n) :
    z = (cyclicPiChain M).add n (Ich M h0 (z 0)) (Tch M h1 (Sch M h2 z)) := by
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have ez : ∀ j, M.zero j = 0 := fun _ => rfl
  funext p
  cases p with
  | zero =>
    simp only [Tch, Ich, Sch, cyclicPiChain, cast_cast, cast_rfl]
    simp only [ea, ez, add_zero]
  | succ q =>
    simp only [Tch, Ich, Sch, cyclicPiChain, cast_cast, cast_rfl]
    simp only [ea, ez, zero_add]

theorem I_add {k n : Int} (h : k = n) (x y : M.obj k) :
    Ich M h (M.add k x y) = (cyclicPiChain M).add n (Ich M h x) (Ich M h y) := by
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have ez : ∀ j, M.zero j = 0 := fun _ => rfl
  funext p
  cases p with
  | zero => simp only [Ich, cyclicPiChain, cast_add]
  | succ q => simp only [Ich, cyclicPiChain]; simp only [ea, ez, add_zero]

theorem T_add {n m : Int} (h : n = m + 2) (x y : (cyclicPiChain M).obj m) :
    Tch M h ((cyclicPiChain M).add m x y) = (cyclicPiChain M).add n (Tch M h x) (Tch M h y) := by
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have ez : ∀ j, M.zero j = 0 := fun _ => rfl
  funext p
  cases p with
  | zero => simp only [Tch, cyclicPiChain]; simp only [ea, ez, add_zero]
  | succ q => simp only [Tch, cyclicPiChain, cast_add]

theorem S_add {n m : Int} (h : m = n - 2) (x y : (cyclicPiChain M).obj n) :
    Sch M h ((cyclicPiChain M).add n x y) = (cyclicPiChain M).add m (Sch M h x) (Sch M h y) := by
  funext p
  simp only [Sch, cyclicPiChain, cast_add]

end pi2

section pimap
variable {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
  (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f)
include hM hN hf

theorem HAx_pi : HAx (cyclicPiChain M) (cyclicPiChain N) (mapCyclicPi f) := by
  refine ⟨fun n x y => funext fun p => hf.1 _ _ _, ?_⟩
  intro n x
  funext p
  simp only [mapCyclicPi, cyclicPiChain, cyclicPiDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast,
    cast_bb, B_BB, BB_cast, cast_BB, f_add f hf, f_bb f hf, f_BB f hf, f_cast]

theorem map_I {k n : Int} (h : k = n) (x : M.obj k) :
    mapCyclicPi f n (Ich M h x) = Ich N h (f k x) := by
  funext p
  cases p with
  | zero => simp only [mapCyclicPi, Ich, f_cast]
  | succ q => simp only [mapCyclicPi, Ich, f_zero f hM hN hf]

theorem map_T {n m : Int} (h : n = m + 2) (x : (cyclicPiChain M).obj m) :
    mapCyclicPi f n (Tch M h x) = Tch N h (mapCyclicPi f m x) := by
  funext p
  cases p with
  | zero => simp only [mapCyclicPi, Tch, f_zero f hM hN hf]
  | succ q => simp only [mapCyclicPi, Tch, f_cast]

theorem map_S {n m : Int} (h : m = n - 2) (x : (cyclicPiChain M).obj n) :
    mapCyclicPi f m (Sch M h x) = Sch N h (mapCyclicPi f n x) := by
  funext p
  simp only [mapCyclicPi, Sch, f_cast]

end pimap


section fin
variable {M : MixedComplexData} (hM : IsMixedComplex M)
include hM

theorem fin_add {n : Int} (a b : (cyclicPiChain M).obj n) (ha : HasFinSupport M n a)
    (hb : HasFinSupport M n b) : HasFinSupport M n ((cyclicPiChain M).add n a b) := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hb
  refine ⟨max K1 K2, fun p hp => ?_⟩
  change M.add _ (a p) (b p) = _
  rw [h1 p (le_of_max_le_left hp), h2 p (le_of_max_le_right hp)]
  exact hM.2.1 _ _

theorem fin_neg {n : Int} (a : (cyclicPiChain M).obj n) (ha : HasFinSupport M n a) :
    HasFinSupport M n ((cyclicPiChain M).neg n a) := by
  obtain ⟨K1, h1⟩ := ha
  refine ⟨K1, fun p hp => ?_⟩
  change M.neg _ (a p) = _
  rw [h1 p hp]
  let _ := grpM M hM
  exact neg_zero

theorem fin_I {k n : Int} (h : k = n) (x : M.obj k) : HasFinSupport M n (Ich M h x) :=
  ⟨1, fun p hp => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rfl⟩

theorem fin_T {n m : Int} (h : n = m + 2) (v : (cyclicPiChain M).obj m) (hv : HasFinSupport M m v) :
    HasFinSupport M n (Tch M h v) := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨K + 1, fun p hp => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  change castObj M _ (v q) = _
  rw [hK q (by omega), cast_zero]

theorem fin_zero {n : Int} : HasFinSupport M n ((cyclicPiChain M).zero n) := ⟨0, fun _ _ => rfl⟩

end fin

theorem fin_map {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f) {n : Int}
    (a : (cyclicPiChain M).obj n) (ha : HasFinSupport M n a) :
    HasFinSupport N n (mapCyclicPi f n a) := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1, fun p hp => by
    change f _ (a p) = _
    rw [h1 p hp, f_zero f hM hN hf]⟩

theorem T1 {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f)
    (HH : ∀ n, RA (hochschildChain M) (hochschildChain N) (fun _ _ => True) (fun _ _ => True) f n) :
    ∀ (K : Nat) (n : Int) (z : (cyclicPiChain M).obj (n + 1)) (x : (cyclicPiChain N).obj (n + 1 + 1)),
      (∀ p, K ≤ p → z p = M.zero _) → (∀ p, K ≤ p → x p = N.zero _) →
      cyclicPiDiff M n z = (cyclicPiChain M).zero n →
      cyclicPiDiff N (n + 1) x = mapCyclicPi f (n + 1) z →
      ∃ z' : (cyclicPiChain M).obj (n + 1 + 1), HasFinSupport M _ z' ∧
        ∃ x' : (cyclicPiChain N).obj (n + 1 + 1 + 1), HasFinSupport N _ x' ∧
        cyclicPiDiff M (n + 1) z' = z ∧
        cyclicPiDiff N (n + 1 + 1) x' =
          (cyclicPiChain N).add _ (mapCyclicPi f _ z') ((cyclicPiChain N).neg _ x) := by
  let _ := grpM M hM
  let _ := grpM N hN
  let _ := grpC (cyclicPiChain M) (CAx_pi hM)
  let _ := grpC (cyclicPiChain N) (CAx_pi hN)
  have hfc := HAx_pi f hM hN hf
  let dM : ∀ a, (cyclicPiChain M).obj (a + 1) →+ (cyclicPiChain M).obj a :=
    fun a => AddMonoidHom.mk' (cyclicPiDiff M a) ((CAx_pi hM).2.2.2.2 a)
  let dN : ∀ a, (cyclicPiChain N).obj (a + 1) →+ (cyclicPiChain N).obj a :=
    fun a => AddMonoidHom.mk' (cyclicPiDiff N a) ((CAx_pi hN).2.2.2.2 a)
  let mF : ∀ a, (cyclicPiChain M).obj a →+ (cyclicPiChain N).obj a :=
    fun a => AddMonoidHom.mk' (mapCyclicPi f a) (hfc.1 a)
  let IM : ∀ k a : Int, k = a → (M.obj k →+ (cyclicPiChain M).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Ich M h) (I_add hM h)
  let IN : ∀ k a : Int, k = a → (N.obj k →+ (cyclicPiChain N).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Ich N h) (I_add hN h)
  let TM : ∀ a c : Int, a = c + 2 → ((cyclicPiChain M).obj c →+ (cyclicPiChain M).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Tch M h) (T_add hM h)
  let TN : ∀ a c : Int, a = c + 2 → ((cyclicPiChain N).obj c →+ (cyclicPiChain N).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Tch N h) (T_add hN h)
  have hcomm : ∀ a (u : (cyclicPiChain M).obj (a + 1)), mF a (dM a u) = dN a (mF (a + 1) u) :=
    hfc.2
  intro K
  induction K with
  | zero =>
    intro n z x hz hx _ _
    have z0 : z = 0 := funext fun p => hz p (Nat.zero_le _)
    have x0 : x = 0 := funext fun p => hx p (Nat.zero_le _)
    refine ⟨0, fin_zero hM, 0, fin_zero hN, ?_, ?_⟩
    · change dM _ 0 = z; rw [map_zero, z0]
    · change dN _ 0 = mF _ 0 + -x; rw [map_zero, map_zero, x0]; abel
  | succ K ih =>
    intro n z x hz hx hDz hDx
    change dM n z = 0 at hDz
    change dN (n + 1) x = mF (n + 1) z at hDx
    set z1 : (cyclicPiChain M).obj (n - 2 + 1) := Sch M (by omega) z with hz1def
    set x1 : (cyclicPiChain N).obj (n - 2 + 1 + 1) := Sch N (by omega) x with hx1def
    have hz1 : ∀ p, K ≤ p → z1 p = M.zero _ := fun p hp => by
      simp only [z1, Sch, hz (p + 1) (by omega), cast_zero]
    have hx1 : ∀ p, K ≤ p → x1 p = N.zero _ := fun p hp => by
      simp only [x1, Sch, hx (p + 1) (by omega), cast_zero]
    have hDz1 : cyclicPiDiff M (n - 2) z1 = (cyclicPiChain M).zero (n - 2) := by
      rw [hz1def, DS hM n (n - 2) (by omega) (by omega) z]
      change Sch M _ (dM n z) = _
      rw [hDz]
      funext p; exact cast_zero M _
    have hDx1 : cyclicPiDiff N (n - 2 + 1) x1 = mapCyclicPi f (n - 2 + 1) z1 := by
      rw [hx1def, DS hN (n + 1) (n - 2 + 1) (by omega) (by omega) x]
      change Sch N _ (dN (n + 1) x) = _
      rw [hDx]
      exact (map_S f hM hN hf _ z).symm
    obtain ⟨w, hw, y, hy, hDw, hDy⟩ := ih (n - 2) z1 x1 hz1 hx1 hDz1 hDx1
    change dM _ w = z1 at hDw
    change dN _ y = mF _ w + -x1 at hDy
    set Tw := TM (n + 1 + 1) (n - 2 + 1 + 1) (by omega) w with hTw
    set Ty := TN (n + 1 + 1 + 1) (n - 2 + 1 + 1 + 1) (by omega) y with hTy
    have hDTw : dM (n + 1) Tw = TM (n + 1) (n - 2 + 1) (by omega) z1 +
        IM _ _ rfl (BB M (by omega) (w 0)) := by
      have := DT hM (n + 1) (n - 2 + 1) (by omega) (by omega) w
      change dM (n + 1) Tw = TM (n + 1) (n - 2 + 1) (by omega) (dM _ w) + IM _ _ rfl _ at this
      rw [this, hDw]
    have hDTy : dN (n + 1 + 1) Ty = TN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) (mF _ w) +
        -(TN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) x1) +
        IN _ _ rfl (BB N (by omega) (y 0)) := by
      have := DT hN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) (by omega) y
      change dN (n + 1 + 1) Ty = TN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) (dN _ y) + IN _ _ rfl _ at this
      rw [this, hDy, map_add, map_neg]
    have hzdec : z = IM _ _ (by omega) (z 0) + TM (n + 1) (n - 2 + 1) (by omega) z1 :=
      decomp hM (n + 1) (n - 2 + 1) (by omega) (by omega) (by omega) z
    have hxdec : x = IN _ _ (by omega) (x 0) + TN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) x1 :=
      decomp hN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) (by omega) (by omega) x
    have hmapT : mF (n + 1 + 1) Tw = TN (n + 1 + 1) (n - 2 + 1 + 1) (by omega) (mF _ w) :=
      map_T f hM hN hf (by omega) w
    set m : M.obj (n + 1) := castObj M (by omega) (z 0) + -(BB M (by omega) (w 0)) with hm
    set c : N.obj (n + 1 + 1) := castObj N (by omega) (x 0) + BB N (by omega) (y 0) with hc
    have hIm : IM _ _ rfl m = IM _ _ (by omega) (z 0) + -(IM _ _ rfl (BB M (by omega) (w 0))) := by
      rw [hm, map_add, map_neg]
      congr 1
      exact I_cast M rfl (by omega) (by omega) (z 0)
    have hIc : IN _ _ rfl c = IN _ _ (by omega) (x 0) + IN _ _ rfl (BB N (by omega) (y 0)) := by
      rw [hc, map_add]
      congr 1
      exact I_cast N rfl (by omega) (by omega) (x 0)
    have hzm : z + -(dM (n + 1) Tw) = IM _ _ rfl m := by
      rw [hIm, hDTw]
      conv_lhs => rw [hzdec]
      abel
    have hxc : x + -(mF (n + 1 + 1) Tw) + dN (n + 1 + 1) Ty = IN _ _ rfl c := by
      rw [hIc, hDTy, hmapT]
      conv_lhs => rw [hxdec]
      abel
    have hbm : M.b n m = M.zero n := by
      apply I_inj M (rfl : n = n)
      have h1 := DI hM (n + 1) n rfl m
      change dM n (IM _ _ rfl m) = IM _ _ rfl (M.b n m) at h1
      change IM _ _ rfl (M.b n m) = IM _ _ rfl 0
      rw [map_zero, ← h1, ← hzm, map_add, map_neg, hDz]
      have h2 := DD_pi hM n Tw
      change dM n (dM (n + 1) Tw) = 0 at h2
      rw [h2]; abel
    have hbc : N.b (n + 1) c = f (n + 1) m := by
      apply I_inj N (rfl : n + 1 = n + 1)
      have h1 := DI hN (n + 1 + 1) (n + 1) rfl c
      change dN (n + 1) (IN _ _ rfl c) = IN _ _ rfl (N.b (n + 1) c) at h1
      have h3 := map_I f hM hN hf (rfl : n + 1 = n + 1) m
      change mF _ (IM _ _ rfl m) = IN _ _ rfl (f _ m) at h3
      change IN _ _ rfl (N.b (n + 1) c) = IN _ _ rfl (f _ m)
      rw [← h1, ← h3, ← hxc, ← hzm, map_add, map_add, map_neg, map_add, map_neg, hDx,
        ← hcomm]
      have h2 := DD_pi hN (n + 1) Ty
      change dN (n + 1) (dN (n + 1 + 1) Ty) = 0 at h2
      rw [h2]; abel
    obtain ⟨m', -, c', -, hbm', hbc'⟩ := HH n m trivial hbm c trivial hbc
    change M.b (n + 1) m' = m at hbm'
    change N.b (n + 1 + 1) c' = f _ m' + -c at hbc'
    refine ⟨Tw + IM _ _ rfl m', fin_add hM _ _ (fin_T hM (by omega) _ hw) (fin_I hM rfl _),
      Ty + IN _ _ rfl c', fin_add hN _ _ (fin_T hN (by omega) _ hy) (fin_I hN rfl _), ?_, ?_⟩
    · have h1 := DI hM (n + 1 + 1) (n + 1) rfl m'
      change dM (n + 1) (IM _ _ rfl m') = IM _ _ rfl (M.b (n + 1) m') at h1
      change dM (n + 1) (Tw + IM _ _ rfl m') = z
      rw [map_add, h1, hbm', ← hzm]
      abel
    · have h1 := DI hN (n + 1 + 1 + 1) (n + 1 + 1) rfl c'
      change dN (n + 1 + 1) (IN _ _ rfl c') = IN _ _ rfl (N.b (n + 1 + 1) c') at h1
      have h3 := map_I f hM hN hf (rfl : n + 1 + 1 = n + 1 + 1) m'
      change mF _ (IM _ _ rfl m') = IN _ _ rfl (f _ m') at h3
      change dN (n + 1 + 1) (Ty + IN _ _ rfl c') = mF _ (Tw + IM _ _ rfl m') + -x
      rw [map_add, h1, hbc', map_add, map_neg, ← hxc, map_add, h3]
      abel


theorem S_I (M : MixedComplexData) {n m k : Int} (h : m = n - 2) (h' : k = n) (x : M.obj k) :
    Sch M h (Ich M h' x) = (cyclicPiChain M).zero m := by
  funext p; exact cast_zero M _

theorem T2 {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f)
    (HS : ∀ n, RA (cyclicPiChain M) (cyclicPiChain N) (HasFinSupport M) (HasFinSupport N)
      (mapCyclicPi f) n) :
    ∀ n, RA (hochschildChain M) (hochschildChain N) (fun _ _ => True) (fun _ _ => True) f n := by
  let _ := grpM M hM
  let _ := grpM N hN
  let _ := grpC (cyclicPiChain M) (CAx_pi hM)
  let _ := grpC (cyclicPiChain N) (CAx_pi hN)
  have hfc := HAx_pi f hM hN hf
  let dM : ∀ a, (cyclicPiChain M).obj (a + 1) →+ (cyclicPiChain M).obj a :=
    fun a => AddMonoidHom.mk' (cyclicPiDiff M a) ((CAx_pi hM).2.2.2.2 a)
  let dN : ∀ a, (cyclicPiChain N).obj (a + 1) →+ (cyclicPiChain N).obj a :=
    fun a => AddMonoidHom.mk' (cyclicPiDiff N a) ((CAx_pi hN).2.2.2.2 a)
  let mF : ∀ a, (cyclicPiChain M).obj a →+ (cyclicPiChain N).obj a :=
    fun a => AddMonoidHom.mk' (mapCyclicPi f a) (hfc.1 a)
  let IM : ∀ k a : Int, k = a → (M.obj k →+ (cyclicPiChain M).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Ich M h) (I_add hM h)
  let IN : ∀ k a : Int, k = a → (N.obj k →+ (cyclicPiChain N).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Ich N h) (I_add hN h)
  let TM : ∀ a c : Int, a = c + 2 → ((cyclicPiChain M).obj c →+ (cyclicPiChain M).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Tch M h) (T_add hM h)
  let TN : ∀ a c : Int, a = c + 2 → ((cyclicPiChain N).obj c →+ (cyclicPiChain N).obj a) :=
    fun _ _ h => AddMonoidHom.mk' (Tch N h) (T_add hN h)
  let SN : ∀ a c : Int, c = a - 2 → ((cyclicPiChain N).obj a →+ (cyclicPiChain N).obj c) :=
    fun _ _ h => AddMonoidHom.mk' (Sch N h) (S_add hN h)
  have hcomm : ∀ a (u : (cyclicPiChain M).obj (a + 1)), mF a (dM a u) = dN a (mF (a + 1) u) :=
    hfc.2
  intro n m _ hbm c _ hbc
  change M.obj (n + 1) at m
  change N.obj (n + 1 + 1) at c
  change M.b n m = 0 at hbm
  change N.b (n + 1) c = f (n + 1) m at hbc
  have hDIm : dM n (IM _ _ rfl m) = 0 := by
    have h1 := DI hM (n + 1) n rfl m
    change dM n (IM _ _ rfl m) = IM _ _ rfl (M.b n m) at h1
    rw [h1, hbm, map_zero]
  have hDIc : dN (n + 1) (IN _ _ rfl c) = mF _ (IM _ _ rfl m) := by
    have h1 := DI hN (n + 1 + 1) (n + 1) rfl c
    change dN (n + 1) (IN _ _ rfl c) = IN _ _ rfl (N.b (n + 1) c) at h1
    have h3 := map_I f hM hN hf (rfl : n + 1 = n + 1) m
    change mF _ (IM _ _ rfl m) = IN _ _ rfl (f _ m) at h3
    rw [h1, hbc, h3]
  obtain ⟨u, hu, v, hv, hDu, hDv⟩ := HS n (IM _ _ rfl m) (fin_I hM rfl m) hDIm
    (IN _ _ rfl c) (fin_I hN rfl c) hDIc
  change dM (n + 1) u = IM _ _ rfl m at hDu
  change dN (n + 1 + 1) v = mF _ u + -(IN _ _ rfl c) at hDv
  set Su : (cyclicPiChain M).obj (n - 1 + 1) := Sch M (by omega) u with hSu
  set Sv : (cyclicPiChain N).obj (n - 1 + 1 + 1) := Sch N (by omega) v with hSv
  have hDSu : cyclicPiDiff M (n - 1) Su = (cyclicPiChain M).zero (n - 1) := by
    rw [hSu, DS hM (n + 1) (n - 1) (by omega) (by omega) u]
    change Sch M _ (dM (n + 1) u) = _
    rw [hDu]
    exact S_I M (by omega) rfl m
  have hDSv : cyclicPiDiff N (n - 1 + 1) Sv = mapCyclicPi f (n - 1 + 1) Su := by
    rw [hSv, DS hN (n + 1 + 1) (n - 1 + 1) (by omega) (by omega) v]
    change SN (n + 1 + 1) (n - 1 + 1) (by omega) (dN (n + 1 + 1) v) = _
    rw [hDv, map_add, map_neg]
    have e1 : SN (n + 1 + 1) (n - 1 + 1) (by omega) (IN _ _ rfl c) = 0 := S_I N (by omega) rfl c
    rw [e1, neg_zero, add_zero]
    exact (map_S f hM hN hf _ u).symm
  obtain ⟨g, hg, k, hk, hDg, hDk⟩ := HS (n - 1) Su
    (by obtain ⟨K, hK⟩ := hu
        exact ⟨K, fun p hp => by
          simp only [Su, Sch, hK (p + 1) (by omega), cast_zero]⟩) hDSu Sv
    (by obtain ⟨K, hK⟩ := hv
        exact ⟨K, fun p hp => by
          simp only [Sv, Sch, hK (p + 1) (by omega), cast_zero]⟩) hDSv
  change dM _ g = Su at hDg
  change dN _ k = mF _ g + -Sv at hDk
  set Tg := TM (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) g with hTg
  set Tk := TN (n + 1 + 1 + 1 + 1) (n - 1 + 1 + 1 + 1) (by omega) k with hTk
  have hDTg : dM (n + 1 + 1) Tg = TM (n + 1 + 1) (n - 1 + 1) (by omega) Su +
      IM _ _ rfl (BB M (by omega) (g 0)) := by
    have := DT hM (n + 1 + 1) (n - 1 + 1) (by omega) (by omega) g
    change dM (n + 1 + 1) Tg = TM (n + 1 + 1) (n - 1 + 1) (by omega) (dM _ g) +
      IM _ _ rfl _ at this
    rw [this, hDg]
  have hDTk : dN (n + 1 + 1 + 1) Tk = TN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) (mF _ g) +
      -(TN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) Sv) +
      IN _ _ rfl (BB N (by omega) (k 0)) := by
    have := DT hN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) (by omega) k
    change dN (n + 1 + 1 + 1) Tk = TN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) (dN _ k) +
      IN _ _ rfl _ at this
    rw [this, hDk, map_add, map_neg]
  have hudec : u = IM _ _ (by omega) (u 0) + TM (n + 1 + 1) (n - 1 + 1) (by omega) Su :=
    decomp hM (n + 1 + 1) (n - 1 + 1) (by omega) (by omega) (by omega) u
  have hvdec : v = IN _ _ (by omega) (v 0) + TN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) Sv :=
    decomp hN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) (by omega) (by omega) v
  have hmapT : mF (n + 1 + 1 + 1) Tg = TN (n + 1 + 1 + 1) (n - 1 + 1 + 1) (by omega) (mF _ g) :=
    map_T f hM hN hf (by omega) g
  set w : M.obj (n + 1 + 1) := castObj M (by omega) (u 0) + -(BB M (by omega) (g 0)) with hw
  set c'' : N.obj (n + 1 + 1 + 1) := castObj N (by omega) (v 0) + BB N (by omega) (k 0) with hc''
  have hIw : IM _ _ rfl w = IM _ _ (by omega) (u 0) + -(IM _ _ rfl (BB M (by omega) (g 0))) := by
    rw [hw, map_add, map_neg]
    congr 1
    exact I_cast M rfl (by omega) (by omega) (u 0)
  have hIc : IN _ _ rfl c'' = IN _ _ (by omega) (v 0) + IN _ _ rfl (BB N (by omega) (k 0)) := by
    rw [hc'', map_add]
    congr 1
    exact I_cast N rfl (by omega) (by omega) (v 0)
  have huw : u + -(dM (n + 1 + 1) Tg) = IM _ _ rfl w := by
    rw [hIw, hDTg]
    conv_lhs => rw [hudec]
    abel
  have hvc : v + -(mF (n + 1 + 1 + 1) Tg) + dN (n + 1 + 1 + 1) Tk = IN _ _ rfl c'' := by
    rw [hIc, hDTk, hmapT]
    conv_lhs => rw [hvdec]
    abel
  have hbw : M.b (n + 1) w = m := by
    apply I_inj M (rfl : n + 1 = n + 1)
    have h1 := DI hM (n + 1 + 1) (n + 1) rfl w
    change dM (n + 1) (IM _ _ rfl w) = IM _ _ rfl (M.b (n + 1) w) at h1
    change IM _ _ rfl (M.b (n + 1) w) = IM _ _ rfl m
    rw [← h1, ← huw, map_add, map_neg, hDu]
    have h2 := DD_pi hM (n + 1) Tg
    change dM (n + 1) (dM (n + 1 + 1) Tg) = 0 at h2
    rw [h2]; abel
  have hbc'' : N.b (n + 1 + 1) c'' = f (n + 1 + 1) w + -c := by
    apply I_inj N (rfl : n + 1 + 1 = n + 1 + 1)
    have h1 := DI hN (n + 1 + 1 + 1) (n + 1 + 1) rfl c''
    change dN (n + 1 + 1) (IN _ _ rfl c'') = IN _ _ rfl (N.b (n + 1 + 1) c'') at h1
    have h3 := map_I f hM hN hf (rfl : n + 1 + 1 = n + 1 + 1) w
    change mF _ (IM _ _ rfl w) = IN _ _ rfl (f _ w) at h3
    change IN _ _ rfl (N.b (n + 1 + 1) c'') = IN _ _ rfl (f _ w + -c)
    have h2 := DD_pi hN (n + 1 + 1) Tk
    change dN (n + 1 + 1) (dN (n + 1 + 1 + 1) Tk) = 0 at h2
    have h4 := hcomm (n + 1 + 1) Tg
    calc IN _ _ rfl (N.b (n + 1 + 1) c'') = dN (n + 1 + 1) (IN _ _ rfl c'') := h1.symm
      _ = dN (n + 1 + 1) (v + -(mF (n + 1 + 1 + 1) Tg) + dN (n + 1 + 1 + 1) Tk) := by rw [hvc]
      _ = dN (n + 1 + 1) v + -(dN (n + 1 + 1) (mF (n + 1 + 1 + 1) Tg)) +
            dN (n + 1 + 1) (dN (n + 1 + 1 + 1) Tk) := by rw [map_add, map_add, map_neg]
      _ = mF _ (u + -(dM (n + 1 + 1) Tg)) + -(IN _ _ rfl c) := by
            rw [h2, hDv, ← h4, map_add, map_neg]; abel
      _ = IN _ _ rfl (f _ w) + -(IN _ _ rfl c) := by rw [huw, h3]
      _ = IN _ _ rfl (f _ w + -c) := by rw [map_add, map_neg]
  exact ⟨w, trivial, c'', trivial, hbw, hbc''⟩


theorem CAx_hoch {M : MixedComplexData} (hM : IsMixedComplex M) : CAx (hochschildChain M) :=
  ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1⟩

theorem HAx_hoch {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hf : IsMixedHom M N f) : HAx (hochschildChain M) (hochschildChain N) f := ⟨hf.1, hf.2.1⟩

theorem SAx_true (C : ChainData) : SAx C (fun _ _ => True) :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem hoch_iff {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f) :
    (∀ n, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) ↔
      ∀ n, RA (hochschildChain M) (hochschildChain N) (fun _ _ => True) (fun _ _ => True) f n := by
  rw [← lemmaA _ _ _ _ f (CAx_hoch hM) (CAx_hoch hN) (HAx_hoch f hf) (SAx_true _) (SAx_true _)
    (fun _ _ _ => trivial) (fun _ => trivial)]
  exact forall_congr' fun n => iso_iff_true (hochschildChain M) (hochschildChain N) f n

theorem sum_iff_RA {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f) :
    (∀ n, IsCyclicSumIso M N f n) ↔
      ∀ n, RA (cyclicPiChain M) (cyclicPiChain N) (HasFinSupport M) (HasFinSupport N)
        (mapCyclicPi f) n := by
  rw [← lemmaA _ _ _ _ _ (CAx_pi hM) (CAx_pi hN) (HAx_pi f hM hN hf)
    ⟨fun _ a b ha hb => fin_add hM a b ha hb, fun _ a ha => fin_neg hM a ha⟩
    ⟨fun _ a b ha hb => fin_add hN a b ha hb, fun _ a ha => fin_neg hN a ha⟩
    (fun _ a ha => fin_map f hM hN hf a ha) (fun _ => fin_zero hM)]
  exact forall_congr' fun n => sum_iff M N f n

theorem part1 {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f) :
    (∀ n, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) ↔
      (∀ n, IsCyclicSumIso M N f n) := by
  rw [hoch_iff f hM hN hf, sum_iff_RA f hM hN hf]
  constructor
  · intro HH n z hz hDz x hx hDx
    obtain ⟨K1, h1⟩ := hz
    obtain ⟨K2, h2⟩ := hx
    exact T1 f hM hN hf HH (max K1 K2) n z x (fun p hp => h1 p (le_of_max_le_left hp))
      (fun p hp => h2 p (le_of_max_le_right hp)) hDz hDx
  · exact T2 f hM hN hf

theorem allfin {M : MixedComplexData} (hb : IsBoundedBelow M) (n : Int)
    (z : (cyclicPiChain M).obj n) : HasFinSupport M n z := by
  obtain ⟨n0, h0⟩ := hb
  refine ⟨(n - n0).toNat + 1, fun p hp => h0 _ (by omega) _⟩

theorem part2 {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f)
    (hbM : IsBoundedBelow M) (hbN : IsBoundedBelow N) :
    (∀ n, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) ↔
      (∀ n, IsHomologyIso (cyclicPiChain M) (cyclicPiChain N) (mapCyclicPi f) n) := by
  rw [part1 f hM hN hf]
  refine forall_congr' fun n => ?_
  have e1 : ∀ n z, HasFinSupport M n z ↔ True := fun n z => iff_true_intro (allfin hbM n z)
  have e2 : ∀ n z, HasFinSupport N n z ↔ True := fun n z => iff_true_intro (allfin hbN n z)
  rw [sum_iff, iso_iff_true]
  simp only [injpart, surjpart, e1, e2]


theorem CAx_neg {M : MixedComplexData} (hM : IsMixedComplex M) : CAx (negCyclicChain M) := by
  refine ⟨fun n x y z => funext fun p => hM.1 _ _ _ _, fun n x => funext fun p => hM.2.1 _ _,
    fun n x => funext fun p => hM.2.2.1 _ _, fun n x y => funext fun p => hM.2.2.2.1 _ _ _, ?_⟩
  intro n x y
  let _ := grpM M hM
  have ea : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  funext p
  cases p with
  | zero =>
    simp only [negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast, cast_bb,
      B_BB, BB_cast, cast_BB, bb_add hM, BB_add hM]
  | succ q =>
    simp only [negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast, cast_bb,
      B_BB, BB_cast, cast_BB, bb_add hM, BB_add hM]
    simp only [ea]
    abel

theorem HAx_neg {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hf : IsMixedHom M N f) : HAx (negCyclicChain M) (negCyclicChain N) (mapNegCyclic f) := by
  refine ⟨fun n x y => funext fun p => hf.1 _ _ _, ?_⟩
  intro n x
  funext p
  cases p with
  | zero =>
    simp only [mapNegCyclic, negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, cast_add, b_bb,
      bb_cast, cast_bb, B_BB, BB_cast, cast_BB, f_add f hf, f_bb f hf, f_BB f hf, f_cast]
  | succ q =>
    simp only [mapNegCyclic, negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, cast_add, b_bb,
      bb_cast, cast_bb, B_BB, BB_cast, cast_BB, f_add f hf, f_bb f hf, f_BB f hf, f_cast]


theorem T3inv {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f) (n : Int)
    (z : (negCyclicChain M).obj (n + 1)) (x : (negCyclicChain N).obj (n + 1 + 1))
    (hDz : negCyclicDiff M n z = (negCyclicChain M).zero n)
    (hDx : negCyclicDiff N (n + 1) x = mapNegCyclic f (n + 1) z) (p : Nat)
    (a : M.obj (n + 2 * (p : Int) + 1 + 1)) (e : N.obj (n + 2 * (p : Int) + 1 + 1 + 1))
    (pm : M.obj (n + 2 * (p : Int) + 1)) (pc : N.obj (n + 2 * (p : Int) + 1 + 1))
    (ha : M.b _ a = pm) (he : N.b _ e = N.add _ (f _ a) (N.neg _ pc))
    (hpm : BB M (by omega : n + 2 * (p : Int) + 1 + 1 = n + 2 * ((p + 1 : Nat) : Int)) pm =
      BB M (by omega) (z p))
    (hpc : BB N (by omega : n + 2 * (p : Int) + 1 + 1 + 1 = n + 2 * ((p + 1 : Nat) : Int) + 1) pc =
      BB N (by omega) (x p)) :
    M.b (n + 2 * ((p + 1 : Nat) : Int))
        (M.add _ (castObj M (by omega) (z (p + 1))) (M.neg _ (BB M (by omega) a))) =
      M.zero _ ∧
    N.b (n + 2 * ((p + 1 : Nat) : Int) + 1)
        (N.add _ (castObj N (by omega) (x (p + 1))) (BB N (by omega) e)) =
      f _ (M.add _ (castObj M (by omega) (z (p + 1))) (M.neg _ (BB M (by omega) a))) := by
  let _ := grpM M hM
  let _ := grpM N hN
  have eaM : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have enM : ∀ j (x : M.obj j), M.neg j x = -x := fun _ _ => rfl
  have ezM : ∀ j, M.zero j = 0 := fun _ => rfl
  have eaN : ∀ j (x y : N.obj j), N.add j x y = x + y := fun _ _ _ => rfl
  have enN : ∀ j (x : N.obj j), N.neg j x = -x := fun _ _ => rfl
  have ezN : ∀ j, N.zero j = 0 := fun _ => rfl
  have hz1 := congrFun hDz (p + 1)
  simp only [negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, cast_add, b_bb, bb_cast, cast_bb,
    B_BB, BB_cast, cast_BB] at hz1
  have h2 := congrArg (BB M (by omega : n + 2 * (p : Int) + 1 + 1 = n + 2 * ((p + 1 : Nat) : Int))) ha
  rw [hpm] at h2
  simp only [b_bb, BB_bb hM] at h2
  have hx1 := congrArg (castObj N (by omega : n + 1 + 2 * ((p + 1 : Nat) : Int) =
    n + 2 * ((p + 1 : Nat) : Int) + 1)) (congrFun hDx (p + 1))
  simp only [negCyclicChain, negCyclicDiff, mapNegCyclic, cast_cast, cast_rfl, cast_add, b_bb,
    bb_cast, cast_bb, B_BB, BB_cast, cast_BB] at hx1
  have h3 := congrArg (BB N (by omega : n + 2 * (p : Int) + 1 + 1 + 1 =
    n + 2 * ((p + 1 : Nat) : Int) + 1)) he
  simp only [b_bb, BB_bb hN, BB_add hN, BB_neg hN, hpc, ← f_BB f hf] at h3
  constructor
  · simp only [b_bb, bb_add hM, bb_neg hM, bb_cast, bb_BB]
    simp only [eaM, enM, ezM] at *
    rw [h2]
    exact hz1
  · simp only [b_bb, bb_add hN, bb_cast, bb_BB, f_add f hf, f_neg f hM hN hf, f_cast]
    simp only [eaN, enN, ezN] at *
    rw [← hx1]
    have h4 : bbBB N (by omega : n + 2 * (p : Int) + 1 + 1 + 1 = n + 2 * ((p + 1 : Nat) : Int) + 1) e =
        BB N (by omega : n + 1 + 1 + 2 * (p : Int) + 1 = n + 2 * ((p + 1 : Nat) : Int) + 1) (x p) +
        -f (n + 2 * ((p + 1 : Nat) : Int) + 1)
          (BB M (by omega : n + 2 * (p : Int) + 1 + 1 + 1 = n + 2 * ((p + 1 : Nat) : Int) + 1) a) := by
      rw [← neg_neg (bbBB N _ e), h3]; abel
    rw [h4]
    abel


theorem T3 {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f)
    (HH : ∀ n, RA (hochschildChain M) (hochschildChain N) (fun _ _ => True) (fun _ _ => True) f n) :
    ∀ n, RA (negCyclicChain M) (negCyclicChain N) (fun _ _ => True) (fun _ _ => True)
      (mapNegCyclic f) n := by
  intro n z _ hDz x _ hDx
  change negCyclicDiff M n z = (negCyclicChain M).zero n at hDz
  change negCyclicDiff N (n + 1) x = mapNegCyclic f (n + 1) z at hDx
  let _ := grpM M hM
  let _ := grpM N hN
  have eaM : ∀ j (x y : M.obj j), M.add j x y = x + y := fun _ _ _ => rfl
  have enM : ∀ j (x : M.obj j), M.neg j x = -x := fun _ _ => rfl
  have ezM : ∀ j, M.zero j = 0 := fun _ => rfl
  have eaN : ∀ j (x y : N.obj j), N.add j x y = x + y := fun _ _ _ => rfl
  have enN : ∀ j (x : N.obj j), N.neg j x = -x := fun _ _ => rfl
  let mn : ∀ p : Nat, M.obj (n + 2 * (p : Int) + 1 + 1) → M.obj (n + 2 * ((p + 1 : Nat) : Int) + 1) :=
    fun p a => M.add _ (castObj M (by omega) (z (p + 1))) (M.neg _ (BB M (by omega) a))
  let cn : ∀ p : Nat, N.obj (n + 2 * (p : Int) + 1 + 1 + 1) →
      N.obj (n + 2 * ((p + 1 : Nat) : Int) + 1 + 1) :=
    fun p e => N.add _ (castObj N (by omega) (x (p + 1))) (BB N (by omega) e)
  let Inv : ∀ p : Nat, M.obj (n + 2 * (p : Int) + 1 + 1) × N.obj (n + 2 * (p : Int) + 1 + 1 + 1) →
      Prop := fun p ae =>
    M.b (n + 2 * ((p + 1 : Nat) : Int)) (mn p ae.1) = M.zero _ ∧
      N.b (n + 2 * ((p + 1 : Nat) : Int) + 1) (cn p ae.2) = f _ (mn p ae.1)
  let SD := fun p : Nat =>
    {ae : M.obj (n + 2 * (p : Int) + 1 + 1) × N.obj (n + 2 * (p : Int) + 1 + 1 + 1) // Inv p ae}
  have pick : ∀ (k : Int) (m : M.obj (k + 1)) (_ : M.b k m = M.zero k) (c : N.obj (k + 1 + 1))
      (_ : N.b (k + 1) c = f (k + 1) m), ∃ ae : M.obj (k + 1 + 1) × N.obj (k + 1 + 1 + 1),
      M.b (k + 1) ae.1 = m ∧ N.b (k + 1 + 1) ae.2 = N.add _ (f _ ae.1) (N.neg _ c) := by
    intro k m hm c hc
    obtain ⟨m', -, c', -, h1, h2⟩ := HH k m trivial hm c trivial hc
    exact ⟨(m', c'), h1, h2⟩
  have hm0 : M.b (n + 2 * ((0 : Nat) : Int))
      (castObj M (by omega : n + 1 + 2 * ((0 : Nat) : Int) = n + 2 * ((0 : Nat) : Int) + 1) (z 0)) =
      M.zero _ := by
    have h := congrFun hDz 0
    simp only [negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, b_bb, bb_cast, cast_bb] at h
    simp only [b_bb, bb_cast]
    exact h
  have hc0 : N.b (n + 2 * ((0 : Nat) : Int) + 1)
      (castObj N (by omega : n + 1 + 1 + 2 * ((0 : Nat) : Int) = n + 2 * ((0 : Nat) : Int) + 1 + 1)
        (x 0)) =
      f _ (castObj M (by omega : n + 1 + 2 * ((0 : Nat) : Int) = n + 2 * ((0 : Nat) : Int) + 1)
        (z 0)) := by
    have h := congrArg (castObj N (by omega : n + 1 + 2 * ((0 : Nat) : Int) =
      n + 2 * ((0 : Nat) : Int) + 1)) (congrFun hDx 0)
    simp only [negCyclicChain, negCyclicDiff, mapNegCyclic, cast_cast, cast_rfl, b_bb, bb_cast,
      cast_bb] at h
    simp only [b_bb, bb_cast, f_cast]
    exact h
  let init : SD 0 :=
    ⟨Classical.choose (pick _ _ hm0 _ hc0), by
      have sp := Classical.choose_spec (pick _ _ hm0 _ hc0)
      exact T3inv f hM hN hf n z x hDz hDx 0 _ _ _ _ sp.1 sp.2
        (by simp only [BB_cast]) (by simp only [BB_cast])⟩
  let step : ∀ p : Nat, SD p → SD (p + 1) := fun p prev =>
    ⟨Classical.choose (pick _ (mn p prev.1.1) prev.2.1 (cn p prev.1.2) prev.2.2), by
      have sp := Classical.choose_spec (pick _ (mn p prev.1.1) prev.2.1 (cn p prev.1.2) prev.2.2)
      refine T3inv f hM hN hf n z x hDz hDx (p + 1) _ _ _ _ sp.1 sp.2 ?_ ?_
      · simp only [mn, BB_add hM, BB_neg hM, BB_cast, BB_BB hM]
        simp only [eaM, enM, ezM, neg_zero, add_zero]
      · simp only [cn, BB_add hN, BB_cast, BB_BB hN]
        simp only [eaN, show ∀ j, N.zero j = 0 from fun _ => rfl, add_zero]⟩
  let sq : ∀ p : Nat, SD p := fun p => Nat.rec (motive := SD) init step p
  have sp0 := Classical.choose_spec (pick _ _ hm0 _ hc0)
  have spS : ∀ p : Nat, M.b _ (sq (p + 1)).1.1 = mn p (sq p).1.1 ∧
      N.b _ (sq (p + 1)).1.2 = N.add _ (f _ (sq (p + 1)).1.1) (N.neg _ (cn p (sq p).1.2)) :=
    fun p => Classical.choose_spec (pick _ (mn p (sq p).1.1) (sq p).2.1 (cn p (sq p).1.2) (sq p).2.2)
  refine ⟨fun p => castObj M (by omega) (sq p).1.1, trivial,
    fun p => castObj N (by omega) (sq p).1.2, trivial, ?_, ?_⟩
  · funext p
    cases p with
    | zero =>
      have h := congrArg (castObj M (by omega : n + 2 * ((0 : Nat) : Int) + 1 =
        n + 1 + 2 * ((0 : Nat) : Int))) sp0.1
      simp only [cast_cast, cast_rfl, b_bb, cast_bb] at h
      simp only [negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, b_bb, bb_cast, cast_bb]
      exact h
    | succ q =>
      have h := congrArg (castObj M (by omega : n + 2 * ((q + 1 : Nat) : Int) + 1 =
        n + 1 + 2 * ((q + 1 : Nat) : Int))) (spS q).1
      simp only [mn, cast_cast, cast_rfl, b_bb, cast_bb, cast_add, cast_neg, cast_BB] at h
      simp only [negCyclicChain, negCyclicDiff, cast_cast, cast_rfl, b_bb, bb_cast, cast_bb, B_BB, BB_cast,
        cast_BB]
      rw [h]
      simp only [eaM, enM]
      abel
  · funext p
    cases p with
    | zero =>
      have h := congrArg (castObj N (by omega : n + 2 * ((0 : Nat) : Int) + 1 + 1 =
        n + 1 + 1 + 2 * ((0 : Nat) : Int))) sp0.2
      simp only [cast_cast, cast_rfl, b_bb, cast_bb, cast_add, cast_neg] at h
      simp only [negCyclicChain, negCyclicDiff, mapNegCyclic, cast_cast, cast_rfl, b_bb, bb_cast, cast_bb, f_cast]
      exact h
    | succ q =>
      have h := congrArg (castObj N (by omega : n + 2 * ((q + 1 : Nat) : Int) + 1 + 1 =
        n + 1 + 1 + 2 * ((q + 1 : Nat) : Int))) (spS q).2
      simp only [cn, cast_cast, cast_rfl, b_bb, cast_bb, cast_add, cast_neg, cast_BB] at h
      simp only [negCyclicChain, negCyclicDiff, mapNegCyclic, cast_cast, cast_rfl, b_bb, bb_cast, cast_bb, B_BB,
        BB_cast, cast_BB, f_cast]
      rw [h]
      simp only [eaN, enN]
      abel


theorem part3 {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (hM : IsMixedComplex M) (hN : IsMixedComplex N) (hf : IsMixedHom M N f) :
    (∀ n, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) →
      (∀ n, IsHomologyIso (negCyclicChain M) (negCyclicChain N) (mapNegCyclic f) n) := by
  rw [hoch_iff f hM hN hf]
  intro HH
  have := (lemmaA _ _ _ _ _ (CAx_neg hM) (CAx_neg hN) (HAx_neg f hf) (SAx_true _) (SAx_true _)
    (fun _ _ _ => trivial) (fun _ => trivial)).2 (T3 f hM hN hf HH)
  exact fun n => (iso_iff_true (negCyclicChain M) (negCyclicChain N) (mapNegCyclic f) n).2 (this n)

theorem zeroMixed_ok : IsMixedComplex zeroMixed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

theorem exMixed_ok : IsMixedComplex exMixed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> apply Prod.ext <;> (try simp [exMixed]) <;> ring

theorem zeroToEx_ok : IsMixedHom zeroMixed exMixed zeroToEx := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [zeroToEx, exMixed]

theorem ex_hoch (n : Int) : IsHomologyIso (hochschildChain zeroMixed) (hochschildChain exMixed)
    zeroToEx n := by
  revert n
  rw [hoch_iff zeroToEx zeroMixed_ok exMixed_ok zeroToEx_ok]
  intro n m _ _ x _ hx
  refine ⟨(), trivial, ((-x.2 : Int), (0 : Int)), trivial, rfl, ?_⟩
  have h1 : x.1 = 0 := by
    have := congrArg Prod.snd hx
    simpa [hochschildChain, exMixed, zeroToEx] using this
  simp [hochschildChain, exMixed, zeroToEx, h1]

theorem castObj_ex {n m : Int} (h : n = m) (u : exMixed.obj n) :
    (castObj exMixed h u : Int × Int) = (u : Int × Int) := by subst h; rfl

theorem castObj_ex0 {n m : Int} (h : n = m) (u : exMixed.obj n) :
    castObj exMixed h u = cast (by rfl) u := by subst h; rfl

theorem castChain_pi_ex0 {n m : Int} (h : n = m) (w : (cyclicPiChain exMixed).obj n) :
    castChain (cyclicPiChain exMixed) h w = cast (congrArg (cyclicPiChain exMixed).obj h) w := by
  subst h; rfl

theorem castChain_per_ex0 {n m : Int} (h : n = m) (w : (perCyclicChain exMixed).obj n) :
    castChain (perCyclicChain exMixed) h w = cast (congrArg (perCyclicChain exMixed).obj h) w := by
  subst h; rfl

theorem castObj_ex2 {n m : Int} (h : n = m) (u : exMixed.obj n) :
    @Eq (exMixed.obj m) (castObj exMixed h u) u := by subst h; rfl

theorem castObj_ex3 {n m : Int} (h : n = m) (u : Int × Int) :
    @Eq (exMixed.obj m) (castObj exMixed h u) u := by subst h; rfl

theorem castChain_pi_ex2 {n m : Int} (h : n = m) (w : (cyclicPiChain exMixed).obj n) (p : Nat) :
    @Eq (exMixed.obj (m - 2 * (p : Int))) (castChain (cyclicPiChain exMixed) h w p) (w p) := by
  subst h; rfl

theorem castChain_per_ex2 {n m : Int} (h : n = m) (w : (perCyclicChain exMixed).obj n) (p : Int) :
    @Eq (exMixed.obj (m - 2 * p)) (castChain (perCyclicChain exMixed) h w p) (w p) := by
  subst h; rfl

theorem castChain_pi_ex {n m : Int} (h : n = m) (w : (cyclicPiChain exMixed).obj n) (p : Nat) :
    (castChain (cyclicPiChain exMixed) h w p : Int × Int) = (w p : Int × Int) := by subst h; rfl

theorem castChain_per_ex {n m : Int} (h : n = m) (w : (perCyclicChain exMixed).obj n) (p : Int) :
    (castChain (perCyclicChain exMixed) h w p : Int × Int) = (w p : Int × Int) := by subst h; rfl

theorem castChain_pi_ex' {n m : Int} (h : n = m) (w : (cyclicPiChain exMixed).obj n) :
    (castChain (cyclicPiChain exMixed) h w : Nat → Int × Int) = (w : Nat → Int × Int) := by
  subst h; rfl

theorem castChain_per_ex' {n m : Int} (h : n = m) (w : (perCyclicChain exMixed).obj n) :
    (castChain (perCyclicChain exMixed) h w : Int → Int × Int) = (w : Int → Int × Int) := by
  subst h; rfl

theorem ex_pi_not (n : Int) : ¬ IsHomologyIso (cyclicPiChain zeroMixed) (cyclicPiChain exMixed)
    (mapCyclicPi zeroToEx) n := by
  intro h
  let w : (cyclicPiChain exMixed).obj n := fun p => (((-1 : Int) ^ p : Int), (0 : Int))
  have hw : (cyclicPiChain exMixed).d (n - 1) (castChain (cyclicPiChain exMixed) (by omega) w) =
      (cyclicPiChain exMixed).zero (n - 1) := by
    rw [castChain_pi_ex0]
    funext p
    simp only [cyclicPiChain, cyclicPiDiff, castObj_ex0]
    show ((0 : Int) + 0, (-1 : Int) ^ p + (-1 : Int) ^ (p + 1)) = ((0 : Int), (0 : Int))
    simp [pow_succ]
  obtain ⟨z, _, y, hy⟩ := h.2 w hw
  have := congrArg (fun v => (v 0 : Int × Int).1) hy
  simp only [cyclicPiChain, cyclicPiDiff, mapCyclicPi, castObj_ex2] at this
  simp [exMixed, zeroToEx, w] at this

theorem ex_per_not (n : Int) : ¬ IsHomologyIso (perCyclicChain zeroMixed) (perCyclicChain exMixed)
    (mapPerCyclic zeroToEx) n := by
  intro h
  let w : (perCyclicChain exMixed).obj n := fun p => ((if Even p then 1 else -1 : Int), (0 : Int))
  have hw : (perCyclicChain exMixed).d (n - 1) (castChain (perCyclicChain exMixed) (by omega) w) =
      (perCyclicChain exMixed).zero (n - 1) := by
    rw [castChain_per_ex0]
    funext p
    simp only [perCyclicChain, perCyclicDiff, castObj_ex0]
    show ((0 : Int) + 0, (if Even p then (1 : Int) else -1) + (if Even (p + 1) then (1 : Int) else -1)) =
      ((0 : Int), (0 : Int))
    by_cases hp : Even p
    · have : ¬ Even (p + 1) := by rw [Int.even_add_one]; exact not_not.mpr hp
      simp [hp, this]
    · have : Even (p + 1) := by rw [Int.even_add_one]; exact hp
      simp [hp, this]
  obtain ⟨z, _, y, hy⟩ := h.2 w hw
  have := congrArg (fun v => (v 0 : Int × Int).1) hy
  simp only [perCyclicChain, perCyclicDiff, mapPerCyclic, castObj_ex2] at this
  simp [exMixed, zeroToEx, w] at this

end OMA.X148w6B

theorem OMA.solution : type_of% @OMA.S_mo_330105.main := by
  refine ⟨fun M N f hM hN hf => OMA.X148w6B.part1 f hM hN hf,
    fun M N f hM hN hf hbM hbN => OMA.X148w6B.part2 f hM hN hf hbM hbN,
    fun M N f hM hN hf => OMA.X148w6B.part3 f hM hN hf, ?_⟩
  have hz := OMA.X148w6B.zeroMixed_ok
  have he := OMA.X148w6B.exMixed_ok
  have hf := OMA.X148w6B.zeroToEx_ok
  have hh := OMA.X148w6B.ex_hoch
  exact ⟨hz, he, hf, hh, (OMA.X148w6B.part1 _ hz he hf).1 hh,
    OMA.X148w6B.part3 _ hz he hf hh, OMA.X148w6B.ex_pi_not, OMA.X148w6B.ex_per_not⟩
