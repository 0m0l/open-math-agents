import OMAStatements.S_mo_130848
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_130848

namespace OMA.X130848

variable {k : Type} [Field k]

instance grZero (V : GrVec k) : Zero V.carrier := ⟨V.zero⟩
instance grAdd (V : GrVec k) : Add V.carrier := ⟨V.add⟩
instance grNeg (V : GrVec k) : Neg V.carrier := ⟨V.neg⟩

instance grACG (V : GrVec k) : AddCommGroup V.carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := V.add_zero
  neg_add_cancel := V.neg_add_cancel
  add_comm := V.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem gr_add (V : GrVec k) (a b : V.carrier) : V.add a b = a + b := rfl
theorem gr_zero (V : GrVec k) : V.zero = 0 := rfl
theorem gr_neg (V : GrVec k) (a : V.carrier) : V.neg a = -a := rfl

def ofGrLin {V W : GrVec k} {d : Int} (f : GrLin V W d) : V.carrier →+ W.carrier where
  toFun := f.fn
  map_zero' := f.map_zero
  map_add' := f.map_add

@[simp] theorem ofGrLin_apply {V W : GrVec k} {d : Int} (f : GrLin V W d) (x : V.carrier) :
    ofGrLin f x = f.fn x := rfl

def smulHom (V : GrVec k) (c : k) : V.carrier →+ V.carrier where
  toFun := V.smul c
  map_zero' := V.smul_zero_right c
  map_add' := V.smul_add c

abbrev TF (X Y : LenGrVec k) := ∀ j n : ℕ, (X n).carrier →+ (Y j).carrier

section
variable {X Y Z W : LenGrVec k}

def cmp (g : TF Y Z) (f : TF X Y) : TF X Z :=
  fun j n => ∑ m ∈ Finset.Ico j (n + 1), (g j m).comp (f m n)

theorem cmp_apply (g : TF Y Z) (f : TF X Y) (j n : ℕ) (x : (X n).carrier) :
    cmp g f j n x = ∑ m ∈ Finset.Ico j (n + 1), g j m (f m n x) := by
  simp [cmp]

theorem tf_ext {f g : TF X Y} (h : ∀ j n x, f j n x = g j n x) : f = g := by
  funext j n; ext x; exact h j n x

def Low (f : TF X Y) : Prop := ∀ j n, n < j → f j n = 0

def SLow (f : TF X Y) : Prop := ∀ j n, n ≤ j → f j n = 0

def ev {d : Int} (F : TriMap X Y d) : TF X Y :=
  fun j n => if h : j ≤ n then ofGrLin (F.block j n h) else 0

theorem ev_le {d : Int} (F : TriMap X Y d) {j n : ℕ} (h : j ≤ n) (x : (X n).carrier) :
    ev F j n x = (F.block j n h).fn x := by
  simp [ev, h]

theorem low_ev {d : Int} (F : TriMap X Y d) : Low (ev F) := by
  intro j n h; simp [ev, show ¬ j ≤ n by omega]

theorem low_cmp (g : TF Y Z) (f : TF X Y) : Low (cmp g f) := by
  intro j n h
  simp [cmp, Finset.Ico_eq_empty_of_le (show n + 1 ≤ j by omega)]

theorem low_add {f g : TF X Y} (hf : Low f) (hg : Low g) : Low (f + g) := by
  intro j n h; simp [hf j n h, hg j n h]

theorem low_neg {f : TF X Y} (hf : Low f) : Low (-f) := by
  intro j n h; simp [hf j n h]

theorem low_sub {f g : TF X Y} (hf : Low f) (hg : Low g) : Low (f - g) := by
  intro j n h; simp [hf j n h, hg j n h]

theorem triEq_iff {d₁ d₂ : Int} (F : TriMap X Y d₁) (G : TriMap X Y d₂) :
    TriEq F G ↔ ev F = ev G := by
  constructor
  · intro h
    apply tf_ext
    intro j n x
    by_cases hj : j ≤ n
    · rw [ev_le F hj, ev_le G hj, h j n hj x]
    · simp [ev, hj]
  · intro h j n hj x
    rw [← ev_le F hj, ← ev_le G hj, h]

theorem grLinSum_fn {V W : GrVec k} {d : Int} (M : ℕ) (f : ℕ → GrLin V W d) (x : V.carrier) :
    (grLinSum M f).fn x = ∑ m ∈ Finset.range M, (f m).fn x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem ev_triComp {d₁ d₂ : Int} (G : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    ev (triComp G F) = cmp (ev G) (ev F) := by
  apply tf_ext
  intro j n x
  rw [cmp_apply]
  by_cases hj : j ≤ n
  · rw [ev_le _ hj]
    simp only [triComp]
    rw [grLinSum_fn, Finset.sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    have hm' : j + m ≤ n := by omega
    rw [dif_pos hm', ev_le G (Nat.le_add_right j m), ev_le F hm']
    rfl
  · rw [Finset.Ico_eq_empty_of_le (show n + 1 ≤ j by omega)]
    simp [ev, hj]

theorem ev_triAdd {d : Int} (F G : TriMap X Y d) : ev (triAdd F G) = ev F + ev G := by
  apply tf_ext
  intro j n x
  by_cases hj : j ≤ n
  · simp only [AddMonoidHom.add_apply, Pi.add_apply]
    rw [ev_le _ hj, ev_le _ hj, ev_le _ hj]
    rfl
  · simp [ev, hj]

theorem ev_triZero (d : Int) : ev (triZero X Y d) = 0 := by
  apply tf_ext
  intro j n x
  by_cases hj : j ≤ n
  · rw [ev_le _ hj]; rfl
  · simp [ev, hj]

def diagT (f : ∀ n, (X n).carrier →+ (Y n).carrier) : TF X Y :=
  fun j n => if h : j = n then (by subst h; exact f j) else 0

theorem diagT_self (f : ∀ n, (X n).carrier →+ (Y n).carrier) (n : ℕ) : diagT f n n = f n := by
  simp [diagT]

theorem diagT_ne (f : ∀ n, (X n).carrier →+ (Y n).carrier) {j n : ℕ} (h : j ≠ n) :
    diagT f j n = 0 := by
  simp [diagT, h]

theorem low_diagT (f : ∀ n, (X n).carrier →+ (Y n).carrier) : Low (diagT f) := by
  intro j n h; exact diagT_ne f (by omega)

def idT : TF X X := diagT (fun _ => AddMonoidHom.id _)

theorem ev_triId : ev (triId X) = idT := by
  apply tf_ext
  intro j n x
  by_cases hj : j = n
  · subst hj
    rw [ev_le _ le_rfl, idT, diagT_self]
    simp [triId]
    rfl
  · rw [idT, diagT_ne _ hj]
    by_cases h2 : j ≤ n
    · rw [ev_le _ h2]
      simp [triId, hj]
      rfl
    · simp [ev, h2]

theorem ev_triDiag {d : Int} (f : ∀ n, GrLin (X n) (Y n) d) :
    ev (triDiag f) = diagT (fun n => ofGrLin (f n)) := by
  apply tf_ext
  intro j n x
  by_cases hj : j = n
  · subst hj
    rw [ev_le _ le_rfl, diagT_self]
    simp [triDiag]
  · rw [diagT_ne _ hj]
    by_cases h2 : j ≤ n
    · rw [ev_le _ h2]
      simp [triDiag, hj]
      rfl
    · simp [ev, h2]


theorem cmp_assoc (h : TF Z W) (g : TF Y Z) (f : TF X Y) :
    cmp (cmp h g) f = cmp h (cmp g f) := by
  apply tf_ext
  intro j n x
  simp only [cmp_apply, map_sum]
  rw [Finset.sum_comm']
  intro l m
  simp only [Finset.mem_Ico]
  omega

theorem cmp_add_left (g g' : TF Y Z) (f : TF X Y) : cmp (g + g') f = cmp g f + cmp g' f := by
  apply tf_ext; intro j n x
  simp [cmp_apply, Finset.sum_add_distrib]

theorem cmp_add_right (g : TF Y Z) (f f' : TF X Y) : cmp g (f + f') = cmp g f + cmp g f' := by
  apply tf_ext; intro j n x
  simp [cmp_apply, Finset.sum_add_distrib]

theorem cmp_neg_left (g : TF Y Z) (f : TF X Y) : cmp (-g) f = -cmp g f := by
  apply tf_ext; intro j n x
  simp [cmp_apply]

theorem cmp_neg_right (g : TF Y Z) (f : TF X Y) : cmp g (-f) = -cmp g f := by
  apply tf_ext; intro j n x
  simp [cmp_apply]

theorem cmp_sub_left (g g' : TF Y Z) (f : TF X Y) : cmp (g - g') f = cmp g f - cmp g' f := by
  rw [sub_eq_add_neg, cmp_add_left, cmp_neg_left, ← sub_eq_add_neg]

theorem cmp_sub_right (g : TF Y Z) (f f' : TF X Y) : cmp g (f - f') = cmp g f - cmp g f' := by
  rw [sub_eq_add_neg, cmp_add_right, cmp_neg_right, ← sub_eq_add_neg]

theorem cmp_zero_left (f : TF X Y) : cmp (0 : TF Y Z) f = 0 := by
  apply tf_ext; intro j n x; simp [cmp_apply]

theorem cmp_zero_right (g : TF Y Z) : cmp g (0 : TF X Y) = 0 := by
  apply tf_ext; intro j n x; simp [cmp_apply]

theorem cmp_diagT_left (d : ∀ n, (Y n).carrier →+ (Z n).carrier) (f : TF X Y) (hf : Low f) :
    cmp (diagT d) f = fun j n => (d j).comp (f j n) := by
  apply tf_ext; intro j n x
  rw [cmp_apply]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j]
    · rw [diagT_self]; rfl
    · intro b _ hb; rw [diagT_ne _ (Ne.symm hb)]; rfl
    · intro h; simp [Finset.mem_Ico] at h; omega
  · rw [Finset.Ico_eq_empty_of_le (show n + 1 ≤ j by omega), hf j n (by omega)]
    simp

theorem cmp_diagT_right (g : TF Y Z) (d : ∀ n, (X n).carrier →+ (Y n).carrier) (hg : Low g) :
    cmp g (diagT d) = fun j n => (g j n).comp (d n) := by
  apply tf_ext; intro j n x
  rw [cmp_apply]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single n]
    · rw [diagT_self]; rfl
    · intro b _ hb; rw [diagT_ne _ hb]; simp
    · intro h; simp [Finset.mem_Ico] at h; omega
  · rw [Finset.Ico_eq_empty_of_le (show n + 1 ≤ j by omega), hg j n (by omega)]
    simp

theorem cmp_diagT_diagT (d : ∀ n, (Y n).carrier →+ (Z n).carrier)
    (e : ∀ n, (X n).carrier →+ (Y n).carrier) :
    cmp (diagT d) (diagT e) = diagT (fun n => (d n).comp (e n)) := by
  rw [cmp_diagT_left _ _ (low_diagT e)]
  apply tf_ext; intro j n x
  by_cases hj : j = n
  · subst hj; simp [diagT_self]
  · simp [diagT_ne _ hj]

theorem id_cmp (f : TF X Y) (hf : Low f) : cmp idT f = f := by
  rw [idT, cmp_diagT_left _ _ hf]; rfl

theorem cmp_id (f : TF X Y) (hf : Low f) : cmp f idT = f := by
  rw [idT, cmp_diagT_right _ _ hf]; rfl

theorem low_idT : Low (idT : TF X X) := low_diagT _

/-- graded-linear blockwise property -/
def Good (d : Int) (f : TF X Y) : Prop :=
  ∀ j n, (∀ c x, f j n ((X n).smul c x) = (Y j).smul c (f j n x)) ∧
    (∀ e x, (X n).isHom e x → (Y j).isHom (e + d) (f j n x))

theorem isHom_sum (V : GrVec k) (e : Int) {ι : Type} (s : Finset ι) (a : ι → V.carrier)
    (h : ∀ i ∈ s, V.isHom e (a i)) : V.isHom e (∑ i ∈ s, a i) :=
  Finset.sum_induction _ (V.isHom e) (fun x y hx hy => V.isHom_add e x y hx hy) (V.isHom_zero e) h

theorem smul_sum (V : GrVec k) (c : k) {ι : Type} (s : Finset ι) (a : ι → V.carrier) :
    V.smul c (∑ i ∈ s, a i) = ∑ i ∈ s, V.smul c (a i) :=
  map_sum (smulHom V c) a s

theorem good_cmp {d₁ d₂ d : Int} (hd : d₁ + d₂ = d) {g : TF Y Z} {f : TF X Y}
    (hg : Good d₂ g) (hf : Good d₁ f) : Good d (cmp g f) := by
  intro j n
  constructor
  · intro c x
    simp only [cmp_apply, smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [(hf m n).1, (hg j m).1]
  · intro e x hx
    simp only [cmp_apply]
    apply isHom_sum
    intro m _
    rw [← hd, ← Int.add_assoc]
    exact (hg j m).2 _ _ ((hf m n).2 e x hx)

theorem good_cmp2 {d₁ d₂ d : Int} {g : TF Y Z} {f : TF X Y}
    (hg : Good d₂ g) (hf : Good d₁ f) (hd : d₁ + d₂ = d) : Good d (cmp g f) :=
  good_cmp hd hg hf

theorem good_add {d : Int} {f g : TF X Y} (hf : Good d f) (hg : Good d g) : Good d (f + g) := by
  intro j n
  constructor
  · intro c x
    simp only [Pi.add_apply, AddMonoidHom.add_apply]
    rw [(hf j n).1, (hg j n).1]
    exact ((Y j).smul_add c _ _).symm
  · intro e x hx
    exact (Y j).isHom_add _ _ _ ((hf j n).2 e x hx) ((hg j n).2 e x hx)

theorem good_neg {d : Int} {f : TF X Y} (hf : Good d f) : Good d (-f) := by
  intro j n
  constructor
  · intro c x
    simp only [Pi.neg_apply, AddMonoidHom.neg_apply]
    rw [(hf j n).1]
    exact ((smulHom (Y j) c).map_neg _).symm
  · intro e x hx
    exact (Y j).isHom_neg _ _ ((hf j n).2 e x hx)

theorem good_sub {d : Int} {f g : TF X Y} (hf : Good d f) (hg : Good d g) : Good d (f - g) := by
  rw [sub_eq_add_neg]; exact good_add hf (good_neg hg)

theorem good_zero (d : Int) : Good d (0 : TF X Y) := by
  intro j n
  constructor
  · intro c x; exact ((Y j).smul_zero_right c).symm
  · intro e x _; exact (Y j).isHom_zero _

theorem good_ev {d : Int} (F : TriMap X Y d) : Good d (ev F) := by
  intro j n
  by_cases hj : j ≤ n
  · constructor
    · intro c x; rw [ev_le F hj, ev_le F hj]; exact (F.block j n hj).map_smul c x
    · intro e x hx; rw [ev_le F hj]; exact (F.block j n hj).map_hom e x hx
  · simp only [ev, hj, dif_neg, not_false_eq_true, AddMonoidHom.zero_apply]
    constructor
    · intro c x; exact ((Y j).smul_zero_right c).symm
    · intro e x _; exact (Y j).isHom_zero _

theorem good_diagT {d : Int} (f : ∀ n, GrLin (X n) (Y n) d) :
    Good d (diagT (fun n => ofGrLin (f n))) := by
  rw [← ev_triDiag]; exact good_ev _

theorem good_idT : Good 0 (idT : TF X X) := by
  rw [← ev_triId]; exact good_ev _

theorem good_blocksum {d : Int} (N : ℕ → ℕ) (f : ℕ → TF X Y) (hf : ∀ r, Good d (f r)) :
    Good d (fun j n => ∑ r ∈ Finset.range (N n), f r j n) := by
  intro j n
  constructor
  · intro c x
    simp only [AddMonoidHom.finsetSum_apply, smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact (hf r j n).1 c x
  · intro e x hx
    simp only [AddMonoidHom.finsetSum_apply]
    apply isHom_sum
    intro r _
    exact (hf r j n).2 e x hx

def realize {d : Int} (f : TF X Y) (hf : Good d f) : TriMap X Y d where
  block := fun j n _ =>
    { fn := f j n
      map_zero := map_zero _
      map_add := map_add _
      map_smul := (hf j n).1
      map_hom := (hf j n).2 }

theorem ev_realize {d : Int} (f : TF X Y) (hf : Good d f) (hl : Low f) :
    ev (realize f hf) = f := by
  apply tf_ext; intro j n x
  by_cases hj : j ≤ n
  · rw [ev_le _ hj]; rfl
  · simp [ev, hj, hl j n (by omega)]


def qpow (q : TF X X) : ℕ → TF X X
  | 0 => idT
  | r + 1 => cmp q (qpow q r)

theorem low_qpow (q : TF X X) (r : ℕ) : Low (qpow q r) := by
  cases r with
  | zero => exact low_idT
  | succ r => exact low_cmp _ _

theorem slow_low {q : TF X Y} (hq : SLow q) : Low q := fun j n h => hq j n (by omega)

theorem qpow_nil {q : TF X X} (hq : SLow q) (r : ℕ) :
    ∀ j n, n < j + r → qpow q r j n = 0 := by
  induction r with
  | zero => intro j n h; exact low_idT j n (by omega)
  | succ r ih =>
    intro j n h
    show cmp q (qpow q r) j n = 0
    unfold cmp
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_Ico] at hm
    by_cases hmj : m ≤ j
    · rw [hq j m hmj]; simp
    · rw [ih m n (by omega)]; simp

theorem qpow_succ' (q : TF X X) (hq : Low q) (r : ℕ) : qpow q (r + 1) = cmp (qpow q r) q := by
  induction r with
  | zero => show cmp q idT = cmp idT q; rw [cmp_id _ hq, id_cmp _ hq]
  | succ r ih =>
    show cmp q (qpow q (r + 1)) = cmp (cmp q (qpow q r)) q
    rw [ih, cmp_assoc]

def geo (q : TF X X) : TF X X := fun j n => ∑ r ∈ Finset.range (n + 1), qpow q r j n

theorem low_geo (q : TF X X) : Low (geo q) := by
  intro j n h
  unfold geo
  apply Finset.sum_eq_zero
  intro r _
  rw [low_qpow q r j n h]

theorem geo_left {q : TF X X} (hq : SLow q) : geo q = idT + cmp q (geo q) := by
  apply tf_ext; intro j n x
  simp only [Pi.add_apply, AddMonoidHom.add_apply, cmp_apply, geo, AddMonoidHom.finsetSum_apply,
    map_sum]
  rw [Finset.sum_comm, Finset.sum_range_succ', Finset.sum_range_succ]
  have e : ∀ r, ∑ m ∈ Finset.Ico j (n + 1), q j m (qpow q r m n x) = qpow q (r + 1) j n x := by
    intro r
    show _ = cmp q (qpow q r) j n x
    rw [cmp_apply]
  simp only [e]
  rw [qpow_nil hq (n + 1) j n (by omega)]
  simp only [AddMonoidHom.zero_apply, add_zero]
  rw [add_comm]
  rfl

theorem geo_right {q : TF X X} (hq : SLow q) : geo q = idT + cmp (geo q) q := by
  apply tf_ext; intro j n x
  simp only [Pi.add_apply, AddMonoidHom.add_apply, cmp_apply, geo, AddMonoidHom.finsetSum_apply]
  have e1 : ∀ m ∈ Finset.Ico j (n + 1), ∑ r ∈ Finset.range (m + 1), qpow q r j m (q m n x) =
      ∑ r ∈ Finset.range (n + 1), qpow q r j m (q m n x) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    apply Finset.sum_subset
    · intro r; simp only [Finset.mem_range]; omega
    · intro r hr hr'
      simp only [Finset.mem_range] at hr hr'
      rw [qpow_nil hq r j m (by omega)]; rfl
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_range_succ', Finset.sum_range_succ]
  have e : ∀ r, ∑ m ∈ Finset.Ico j (n + 1), qpow q r j m (q m n x) = qpow q (r + 1) j n x := by
    intro r
    rw [qpow_succ' q (slow_low hq), cmp_apply]
  simp only [e]
  rw [qpow_nil hq (n + 1) j n (by omega)]
  simp only [AddMonoidHom.zero_apply, add_zero]
  rw [add_comm]
  rfl

theorem good_qpow {q : TF X X} (hq : Good 0 q) (r : ℕ) : Good 0 (qpow q r) := by
  induction r with
  | zero => exact good_idT
  | succ r ih => exact good_cmp (by simp) hq ih

theorem good_geo {q : TF X X} (hq : Good 0 q) : Good 0 (geo q) :=
  good_blocksum (fun n => n + 1) (qpow q) (good_qpow hq)


theorem hom_comm {A : BarAInf X} {B : BarAInf Y} (F : BarAInfHom A B) :
    cmp (ev F.map) (ev A.b) = cmp (ev B.b) (ev F.map) := by
  rw [← ev_triComp, ← ev_triComp, ← triEq_iff]; exact F.comm

/-- the inverse construction on the TF level -/
theorem tf_inverse (F : TriMap X Y 0) (hgF : Good 0 (ev F))
    (inv : ∀ n, GrLin (Y n) (X n) 0)
    (hl : ∀ n x, (inv n).fn ((F.block n n (Nat.le_refl n)).fn x) = x)
    (hr : ∀ n y, (F.block n n (Nat.le_refl n)).fn ((inv n).fn y) = y) :
    ∃ G : TF Y X, Good 0 G ∧ Low G ∧ cmp (ev F) G = idT ∧ cmp G (ev F) = idT := by
  set Dg : TF X Y := diagT (fun n => ofGrLin (F.block n n le_rfl)) with hDg
  set Di : TF Y X := diagT (fun n => ofGrLin (inv n)) with hDi
  set S : TF X Y := ev F - Dg with hS
  set u : TF X X := -cmp Di S with hu
  have hDiDg : cmp Di Dg = idT := by
    rw [hDi, hDg, cmp_diagT_diagT, idT]
    congr 1; funext n; ext x; exact hl n x
  have hDgDi : cmp Dg Di = idT := by
    rw [hDi, hDg, cmp_diagT_diagT, idT]
    congr 1; funext n; ext x; exact hr n x
  have lowS : Low S := low_sub (low_ev F) (low_diagT _)
  have hSnn : ∀ n, S n n = 0 := by
    intro n; ext x
    simp only [hS, hDg, Pi.sub_apply, AddMonoidHom.sub_apply, diagT_self, ofGrLin_apply,
      ev_le F (le_refl n), sub_self, AddMonoidHom.zero_apply]
  have slu : SLow u := by
    intro j n h
    rcases Nat.lt_or_ge n j with h1 | h1
    · simp [hu, low_cmp Di S j n h1]
    · have : j = n := by omega
      subst this
      simp only [hu, Pi.neg_apply, neg_eq_zero]
      rw [hDi, cmp_diagT_left _ _ lowS]
      simp [hSnn]
  have gu : Good 0 u := by
    apply good_neg
    exact good_cmp (by simp) (good_diagT inv) (good_sub hgF (good_diagT (fun n => F.block n n le_rfl)))
  have hF : ev F = Dg + S := by rw [hS]; abel
  have hDiF : cmp Di (ev F) = idT - u := by
    rw [hF, cmp_add_right, hDiDg, hu]; abel
  have hF2 : ev F = cmp Dg (idT - u) := by
    rw [← hDiF, ← cmp_assoc, hDgDi, id_cmp _ (low_ev F)]
  refine ⟨cmp (geo u) Di, good_cmp (by simp) (good_geo gu) (good_diagT inv), low_cmp _ _, ?_, ?_⟩
  · rw [hF2, cmp_assoc, ← cmp_assoc (idT - u), cmp_sub_left, id_cmp _ (low_geo u)]
    have : geo u - cmp u (geo u) = idT := by
      rw [sub_eq_iff_eq_add]; exact geo_left slu
    rw [this, id_cmp _ (low_diagT _), hDgDi]
  · rw [cmp_assoc, hDiF, cmp_sub_right, cmp_id _ (low_geo u)]
    rw [sub_eq_iff_eq_add]; exact geo_right slu

theorem part1 (A : BarAInf X) (B : BarAInf Y) (F : BarAInfHom A B) (hD : DiagInv F.map) :
      ∃ G : BarAInfHom B A,
        TriEq (triComp F.map G.map) (triId Y) ∧
        TriEq (triComp G.map F.map) (triId X) ∧
        (∀ G' : BarAInfHom B A,
          TriEq (triComp F.map G'.map) (triId Y) → TriEq G'.map G.map) := by
  obtain ⟨g, gg, lg, h1, h2⟩ := tf_inverse F.map (good_ev _) hD.inv hD.left_inv hD.right_inv
  have hc := hom_comm F
  have comm : cmp g (ev B.b) = cmp (ev A.b) g := by
    calc cmp g (ev B.b) = cmp (cmp g (ev B.b)) (cmp (ev F.map) g) := by
          rw [h1, cmp_id _ (low_cmp _ _)]
      _ = cmp g (cmp (cmp (ev B.b) (ev F.map)) g) := by simp only [cmp_assoc]
      _ = cmp (cmp g (ev F.map)) (cmp (ev A.b) g) := by rw [← hc]; simp only [cmp_assoc]
      _ = cmp (ev A.b) g := by rw [h2, id_cmp _ (low_cmp _ _)]
  let G : BarAInfHom B A := ⟨realize g gg, by
    rw [triEq_iff, ev_triComp, ev_triComp, ev_realize g gg lg]; exact comm⟩
  have eG : ev G.map = g := ev_realize g gg lg
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [triEq_iff, ev_triComp, ev_triId, eG, h1]
  · rw [triEq_iff, ev_triComp, ev_triId, eG, h2]
  · intro G' h'
    rw [triEq_iff, ev_triComp, ev_triId] at h'
    rw [triEq_iff, eG]
    calc ev G'.map = cmp idT (ev G'.map) := (id_cmp _ (low_ev _)).symm
      _ = cmp (cmp g (ev F.map)) (ev G'.map) := by rw [h2]
      _ = g := by rw [cmp_assoc, h', cmp_id _ lg]

theorem part2 (A : BarAInf X)
      (MK MKS : BarAInf Y)
      (FK : BarAInfHom MK A) (GKS : BarAInfHom A MKS)
      (hD : DiagInv (triComp GKS.map FK.map)) :
      ∃ (Phi : BarAInfHom MK MKS) (Psi : BarAInfHom MKS MK),
        TriEq Phi.map (triComp GKS.map FK.map) ∧
        TriEq (triComp Phi.map Psi.map) (triId Y) ∧
        TriEq (triComp Psi.map Phi.map) (triId Y) := by
  have c1 := hom_comm FK
  have c2 := hom_comm GKS
  let Phi : BarAInfHom MK MKS := ⟨triComp GKS.map FK.map, by
    rw [triEq_iff, ev_triComp, ev_triComp, ev_triComp]
    rw [cmp_assoc, c1, ← cmp_assoc, c2, cmp_assoc, ev_triComp]⟩
  obtain ⟨G, h1, h2, -⟩ := part1 MK MKS Phi hD
  exact ⟨Phi, G, fun _ _ _ _ => rfl, h1, h2⟩


theorem cmp_nn (g : TF Y Z) (f : TF X Y) (n : ℕ) : cmp g f n n = (g n n).comp (f n n) := by
  simp [cmp, Nat.Ico_succ_singleton]

theorem diagT_zero : diagT (fun n => (0 : (X n).carrier →+ (Y n).carrier)) = 0 := by
  apply tf_ext; intro j n x
  by_cases h : j = n
  · subst h; simp [diagT_self]
  · simp [diagT_ne _ h]

theorem diagT_add (f g : ∀ n, (X n).carrier →+ (Y n).carrier) :
    diagT f + diagT g = diagT (fun n => f n + g n) := by
  apply tf_ext; intro j n x
  by_cases h : j = n
  · subst h; simp [diagT_self]
  · simp [diagT_ne _ h]

theorem diagT_sub (f g : ∀ n, (X n).carrier →+ (Y n).carrier) :
    diagT f - diagT g = diagT (fun n => f n - g n) := by
  apply tf_ext; intro j n x
  by_cases h : j = n
  · subst h; simp [diagT_self]
  · simp [diagT_ne _ h]

theorem diagT_congr {f g : ∀ n, (X n).carrier →+ (Y n).carrier} (h : ∀ n x, f n x = g n x) :
    diagT f = diagT g := by
  congr 1; funext n; ext x; exact h n x


theorem bpl (S : BarSDR X Y) (P : StrictPert S) : ∃ (b : TF Y Y) (Fh : TF Y X) (Gh : TF X Y),
    Good 1 b ∧ Good 0 Fh ∧ Good 0 Gh ∧ Low b ∧ Low Fh ∧ Low Gh ∧
    cmp b b = 0 ∧ cmp Fh b = cmp (ev (perturbedAInf S P).b) Fh ∧
    cmp Gh (ev (perturbedAInf S P).b) = cmp b Gh ∧ cmp Gh Fh = idT ∧
    (∀ n, b n n = 0) ∧ (∀ n, Fh n n = ofGrLin (S.i n)) ∧ (∀ n, Gh n n = ofGrLin (S.p n)) := by
  set D : TF X X := diagT (fun n => ofGrLin (S.dX n)) with hD
  set H : TF X X := diagT (fun n => ofGrLin (S.h n)) with hH
  set I : TF Y X := diagT (fun n => ofGrLin (S.i n)) with hI
  set Pp : TF X Y := diagT (fun n => ofGrLin (S.p n)) with hP
  set δ : TF X X := ev P.delta with hδ
  have ePert : ev (perturbedAInf S P).b = D + δ := by
    simp only [perturbedAInf, ev_triAdd, ev_triDiag, hD, hδ]
  have lD : Low D := low_diagT _
  have lH : Low H := low_diagT _
  have lI : Low I := low_diagT _
  have lP : Low Pp := low_diagT _
  have lδ : Low δ := low_ev _
  have δnn : ∀ n, δ n n = 0 := by
    intro n; ext x; rw [hδ, ev_le _ le_rfl]; exact P.strict_diag n x
  -- basic contraction identities
  have hDD : cmp D D = 0 := by
    rw [hD, cmp_diagT_diagT, ← diagT_zero]; apply diagT_congr; intro n x; exact S.dX_sq n x
  have hDI : cmp D I = 0 := by
    rw [hD, hI, cmp_diagT_diagT, ← diagT_zero]; apply diagT_congr; intro n x; exact S.dX_i n x
  have hPD : cmp Pp D = 0 := by
    rw [hD, hP, cmp_diagT_diagT, ← diagT_zero]; apply diagT_congr; intro n x; exact S.p_dX n x
  have hPI : cmp Pp I = idT := by
    rw [hI, hP, cmp_diagT_diagT, idT]; apply diagT_congr; intro n x; exact S.p_i n x
  have hHH : cmp H H = 0 := by
    rw [hH, cmp_diagT_diagT, ← diagT_zero]; apply diagT_congr; intro n x; exact S.h_sq n x
  have hHI : cmp H I = 0 := by
    rw [hH, hI, cmp_diagT_diagT, ← diagT_zero]; apply diagT_congr; intro n x; exact S.h_i n x
  have hPH : cmp Pp H = 0 := by
    rw [hH, hP, cmp_diagT_diagT, ← diagT_zero]; apply diagT_congr; intro n x; exact S.p_h n x
  have hIP : cmp I Pp = idT - cmp D H - cmp H D := by
    rw [hI, hP, hD, hH, cmp_diagT_diagT, cmp_diagT_diagT, cmp_diagT_diagT, idT, diagT_sub,
      diagT_sub]
    apply diagT_congr; intro n x
    have := S.homotopy n x
    simp only [gr_add, gr_neg] at this
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, ofGrLin_apply,
      AddMonoidHom.id_apply]
    rw [sub_sub, this]; abel
  have hsq : cmp (D + δ) (D + δ) = 0 := by
    have := P.pert_sq
    rw [triEq_iff, ev_triComp, ev_triAdd, ev_triDiag, ev_triZero] at this
    exact this
  -- perturbation series
  set q : TF X X := -cmp δ H with hq
  set q2 : TF X X := -cmp H δ with hq2
  have sq : SLow q := by
    intro j n h
    rw [hq, cmp_diagT_right _ _ lδ]
    rcases Nat.lt_or_ge n j with h1 | h1
    · simp [lδ j n h1]
    · have : j = n := by omega
      subst this; simp [δnn]
  have sq2 : SLow q2 := by
    intro j n h
    rw [hq2, cmp_diagT_left _ _ lδ]
    rcases Nat.lt_or_ge n j with h1 | h1
    · simp [lδ j n h1]
    · have : j = n := by omega
      subst this; simp [δnn]
  set A : TF X X := cmp (geo q) δ with hA
  have lA : Low A := low_cmp _ _
  have Ann : ∀ n, A n n = 0 := by intro n; rw [hA, cmp_nn, δnn]; simp
  have gl := geo_left sq
  have gr := geo_right sq
  have gl2 := geo_left sq2
  have gr2 := geo_right sq2
  -- L1 : A = δ - δ H A
  have L1 : cmp δ (cmp H A) = δ - A := by
    have e : cmp q (geo q) = geo q - idT := by rw [eq_sub_iff_add_eq, add_comm, ← gl]
    have : cmp q A = A - δ := by
      rw [hA, ← cmp_assoc, e, cmp_sub_left, id_cmp _ lδ]
    rw [hq, cmp_neg_left, cmp_assoc] at this
    rw [← neg_neg (cmp δ (cmp H A)), this]; abel
  have L2 : cmp A (cmp H δ) = δ - A := by
    have e : cmp (geo q) q = geo q - idT := by rw [eq_sub_iff_add_eq, add_comm, ← gr]
    have : cmp A (cmp H δ) = -cmp (cmp (geo q) q) δ := by
      rw [hA, hq, cmp_neg_right, cmp_neg_left, cmp_assoc, cmp_assoc, cmp_assoc, neg_neg]
    rw [this, e, cmp_sub_left, id_cmp _ lδ, ← hA]; abel
  have LA : cmp (idT - q) A = δ := by
    rw [cmp_sub_left, id_cmp _ lA, hq, cmp_neg_left, cmp_assoc, L1]; abel
  have AR : cmp A (idT - q2) = δ := by
    rw [cmp_sub_right, cmp_id _ lA, hq2, cmp_neg_right, L2]; abel
  have Lval : idT - q = idT + cmp δ H := by rw [hq, sub_neg_eq_add]
  have Rval : idT - q2 = idT + cmp H δ := by rw [hq2, sub_neg_eq_add]
  set E : TF X X := cmp D A + cmp A D + cmp A (cmp I (cmp Pp A)) with hEdef
  have lE : Low E := low_add (low_add (low_cmp _ _) (low_cmp _ _)) (low_cmp _ _)
  have K : cmp (cmp (idT - q) E) (idT - q2) = 0 := by
    have t1 : cmp (cmp (idT - q) (cmp D A)) (idT - q2) = cmp D δ + cmp δ (cmp H (cmp D δ)) := by
      rw [cmp_assoc, cmp_assoc, AR, Lval, cmp_add_left, id_cmp _ (low_cmp _ _), cmp_assoc]
    have t2 : cmp (cmp (idT - q) (cmp A D)) (idT - q2) = cmp δ D + cmp δ (cmp D (cmp H δ)) := by
      rw [← cmp_assoc, LA, Rval, cmp_add_right, cmp_id _ (low_cmp _ _), cmp_assoc]
    have t3 : cmp (cmp (idT - q) (cmp A (cmp I (cmp Pp A)))) (idT - q2) =
        cmp δ (cmp I (cmp Pp δ)) := by
      rw [← cmp_assoc (idT - q) A, LA, cmp_assoc, cmp_assoc, cmp_assoc, AR]
    have e3 : cmp δ (cmp H (cmp D δ)) + cmp δ (cmp D (cmp H δ)) + cmp δ (cmp I (cmp Pp δ)) =
        cmp δ δ := by
      have h1 : cmp H D + cmp D H + cmp I Pp = idT := by rw [hIP]; abel
      have h2 := congrArg (fun Z => cmp δ (cmp Z δ)) h1
      simp only [cmp_add_left, cmp_add_right, cmp_assoc, id_cmp _ lδ] at h2
      exact h2
    have hsq' : cmp D δ + cmp δ D + cmp δ δ = 0 := by
      have h1 := hsq
      simp only [cmp_add_left, cmp_add_right, hDD] at h1
      rw [← h1]; abel
    rw [cmp_add_right, cmp_add_right, cmp_add_left, cmp_add_left, t1, t2, t3]
    rw [← hsq', ← e3]; abel
  have hE : E = 0 := by
    have g1 : cmp (geo q) (idT - q) = idT := by
      rw [cmp_sub_right, cmp_id _ (low_geo q), sub_eq_iff_eq_add]; exact gr
    have g2 : cmp (idT - q2) (geo q2) = idT := by
      rw [cmp_sub_left, id_cmp _ (low_geo q2), sub_eq_iff_eq_add]; exact gl2
    calc E = cmp (cmp (geo q) (idT - q)) (cmp E (cmp (idT - q2) (geo q2))) := by
          rw [g1, g2, cmp_id _ lE, id_cmp _ lE]
      _ = cmp (geo q) (cmp (cmp (cmp (idT - q) E) (idT - q2)) (geo q2)) := by
          simp only [cmp_assoc]
      _ = 0 := by rw [K, cmp_zero_left, cmp_zero_right]
  have hE' : ∀ {W : LenGrVec k} (Z : TF W X),
      cmp A (cmp I (cmp Pp (cmp A Z))) = -cmp D (cmp A Z) - cmp A (cmp D Z) := by
    intro W Z
    have h1 := congrArg (fun T => cmp T Z) hE
    simp only [hEdef, cmp_add_left, cmp_assoc, cmp_zero_left] at h1
    calc cmp A (cmp I (cmp Pp (cmp A Z))) =
        (cmp D (cmp A Z) + cmp A (cmp D Z) + cmp A (cmp I (cmp Pp (cmp A Z)))) -
          cmp D (cmp A Z) - cmp A (cmp D Z) := by abel
      _ = _ := by rw [h1]; abel
  have hPD' : ∀ {W : LenGrVec k} (Z : TF W X), cmp Pp (cmp D Z) = 0 := by
    intro W Z; rw [← cmp_assoc, hPD, cmp_zero_left]
  have hPH' : ∀ {W : LenGrVec k} (Z : TF W X), cmp Pp (cmp H Z) = 0 := by
    intro W Z; rw [← cmp_assoc, hPH, cmp_zero_left]
  have hHH' : ∀ {W : LenGrVec k} (Z : TF W X), cmp H (cmp H Z) = 0 := by
    intro W Z; rw [← cmp_assoc, hHH, cmp_zero_left]
  -- goodness
  have gD : Good 1 D := good_diagT _
  have gH : Good (-1) H := good_diagT _
  have gI : Good 0 I := good_diagT _
  have gP : Good 0 Pp := good_diagT _
  have gδ : Good 1 δ := good_ev _
  have gq : Good 0 q := good_neg (good_cmp (by norm_num) gδ gH)
  have gA : Good 1 A := good_cmp (by norm_num) (good_geo gq) gδ
  have gAI : Good 1 (cmp A I) := good_cmp2 gA gI (by norm_num)
  have gAH : Good 0 (cmp A H) := good_cmp2 gA gH (by norm_num)
  refine ⟨cmp Pp (cmp A I), I - cmp H (cmp A I), Pp - cmp Pp (cmp A H),
    good_cmp2 gP gAI (by norm_num),
    good_sub gI (good_cmp2 gH gAI (by norm_num)),
    good_sub gP (good_cmp2 gP gAH (by norm_num)),
    low_cmp _ _, low_sub lI (low_cmp _ _), low_sub lP (low_cmp _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- b ∘ b = 0
    simp only [cmp_assoc]
    rw [hE' I, cmp_sub_right, cmp_neg_right, hDI, cmp_zero_right, cmp_zero_right, hPD']
    simp
  · -- F comm
    have x1 : cmp I (cmp Pp (cmp A I)) =
        cmp A I - cmp D (cmp H (cmp A I)) - cmp H (cmp D (cmp A I)) := by
      rw [← cmp_assoc, hIP, cmp_sub_left, cmp_sub_left, id_cmp _ (low_cmp _ _), cmp_assoc D H,
        cmp_assoc H D]
    have x2 : cmp (cmp H (cmp A I)) (cmp Pp (cmp A I)) = -cmp H (cmp D (cmp A I)) := by
      simp only [cmp_assoc]
      rw [hE' I, cmp_sub_right, cmp_neg_right, hDI, cmp_zero_right, cmp_zero_right, sub_zero]
    have x3 : cmp δ (cmp H (cmp A I)) = cmp δ I - cmp A I := by
      rw [← cmp_assoc H, ← cmp_assoc δ, L1, cmp_sub_left]
    rw [ePert, cmp_sub_left, x1, x2, cmp_sub_right, cmp_add_left, cmp_add_left, hDI, x3]
    abel
  · -- G comm
    have y1 : cmp (cmp Pp (cmp A H)) δ = cmp Pp δ - cmp Pp A := by
      rw [cmp_assoc, cmp_assoc, L2, cmp_sub_right]
    have y2 : cmp (cmp Pp (cmp A I)) Pp =
        cmp Pp A - cmp Pp (cmp A (cmp D H)) - cmp Pp (cmp A (cmp H D)) := by
      rw [cmp_assoc, cmp_assoc, hIP]
      simp only [cmp_sub_right]
      rw [cmp_id _ lA]
    have y3 : cmp (cmp Pp (cmp A I)) (cmp Pp (cmp A H)) = -cmp Pp (cmp A (cmp D H)) := by
      simp only [cmp_assoc]
      rw [hE' H, cmp_sub_right, cmp_neg_right, hPD']
      simp
    have y4 : cmp (cmp Pp (cmp A H)) D = cmp Pp (cmp A (cmp H D)) := by
      simp only [cmp_assoc]
    rw [ePert, cmp_add_right, cmp_sub_left, cmp_sub_left, hPD, y1, y4, cmp_sub_right, y2, y3]
    abel
  · -- G ∘ F = id
    simp only [cmp_sub_left, cmp_sub_right, cmp_assoc]
    simp only [hPI, hPH', hHI, hHH', cmp_zero_right, sub_zero]
  · intro n; rw [cmp_nn, cmp_nn, Ann]; simp
  · intro n
    simp only [Pi.sub_apply, cmp_nn, Ann, hI, diagT_self]
    simp
  · intro n
    simp only [Pi.sub_apply, cmp_nn, Ann, hP, diagT_self]
    simp


def compHom {A : BarAInf X} {B : BarAInf Y} {C : BarAInf Z} (F : BarAInfHom A B)
    (G : BarAInfHom B C) : BarAInfHom A C :=
  ⟨triComp G.map F.map, by
    have c1 := hom_comm F
    have c2 := hom_comm G
    rw [triEq_iff, ev_triComp, ev_triComp, ev_triComp]
    rw [cmp_assoc, c1, ← cmp_assoc, c2, cmp_assoc, ev_triComp]⟩

theorem part3 (S : BarSDR X Y) (P : StrictPert S) :
      ∃ (MKS : BarAInf Y)
        (FKS : BarAInfHom MKS (perturbedAInf S P))
        (GKS : BarAInfHom (perturbedAInf S P) MKS),
        IsMinimal MKS ∧
        TriEq (triComp GKS.map FKS.map) (triId Y) ∧
        (∀ n y, (FKS.map.block n n (Nat.le_refl n)).fn y = (S.i n).fn y) ∧
        (∀ n x, (GKS.map.block n n (Nat.le_refl n)).fn x = (S.p n).fn x) ∧
        (∀ (MK : BarAInf Y) (FK : BarAInfHom MK (perturbedAInf S P)),
          (∀ n y, (S.p n).fn ((FK.map.block n n (Nat.le_refl n)).fn y) = y) →
          ∃ (Phi : BarAInfHom MK MKS) (Psi : BarAInfHom MKS MK),
            TriEq Phi.map (triComp GKS.map FK.map) ∧
            (∀ n y, (Phi.map.block n n (Nat.le_refl n)).fn y = y) ∧
            TriEq (triComp Phi.map Psi.map) (triId Y) ∧
            TriEq (triComp Psi.map Phi.map) (triId Y)) := by
  obtain ⟨b, Fh, Gh, gb, gF, gG, lb, lF, lG, hbb, hFc, hGc, hGF, hbn, hFn, hGn⟩ := bpl S P
  have eb : ev (realize b gb) = b := ev_realize b gb lb
  have eF : ev (realize Fh gF) = Fh := ev_realize Fh gF lF
  have eG : ev (realize Gh gG) = Gh := ev_realize Gh gG lG
  have hbsq : TriEq (triComp (realize b gb) (realize b gb)) (triZero Y Y 2) := by
    rw [triEq_iff, ev_triComp, eb, ev_triZero]; exact hbb
  let MKS : BarAInf Y := ⟨realize b gb, hbsq⟩
  have eMb : ev MKS.b = b := eb
  let FKS : BarAInfHom MKS (perturbedAInf S P) := ⟨realize Fh gF, by
    rw [triEq_iff, ev_triComp, ev_triComp, eMb, eF]; exact hFc⟩
  let GKS : BarAInfHom (perturbedAInf S P) MKS := ⟨realize Gh gG, by
    rw [triEq_iff, ev_triComp, ev_triComp, eMb, eG]; exact hGc⟩
  have eFK : ev FKS.map = Fh := eF
  have eGK : ev GKS.map = Gh := eG
  refine ⟨MKS, FKS, GKS, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    rw [← ev_le MKS.b le_rfl, eMb, hbn]; rfl
  · rw [triEq_iff, ev_triComp, ev_triId, eFK, eGK, hGF]
  · intro n y
    rw [← ev_le FKS.map le_rfl, eFK, hFn]; rfl
  · intro n x
    rw [← ev_le GKS.map le_rfl, eGK, hGn]; rfl
  · intro MK FK hpF
    let Phi : BarAInfHom MK MKS := compHom FK GKS
    have hdiag : ∀ n y, (Phi.map.block n n (Nat.le_refl n)).fn y = y := by
      intro n y
      rw [← ev_le Phi.map le_rfl]
      show ev (triComp GKS.map FK.map) n n y = y
      rw [ev_triComp, cmp_nn, eGK, hGn]
      simp only [AddMonoidHom.comp_apply, ofGrLin_apply]
      rw [ev_le FK.map le_rfl]
      exact hpF n y
    let hDI : DiagInv Phi.map :=
      { inv := fun n => grLinId (Y n)
        left_inv := fun n x => hdiag n x
        right_inv := fun n x => hdiag n x }
    obtain ⟨G, h1, h2, -⟩ := part1 MK MKS Phi hDI
    exact ⟨Phi, G, fun _ _ _ _ => rfl, hdiag, h1, h2⟩

end

/-! ### Part 4: an explicit witness -/

def kV (k : Type) [Field k] : GrVec k where
  carrier := k
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun c a => c * a
  isHom := fun _ _ => True
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_zero := fun a => add_zero a
  neg_add_cancel := fun a => neg_add_cancel a
  add_comm := fun a b => add_comm a b
  smul_zero_right := fun c => mul_zero c
  smul_add := fun c a b => mul_add c a b
  isHom_zero := fun _ => trivial
  isHom_add := fun _ _ _ _ _ => trivial
  isHom_neg := fun _ _ _ => trivial

def kId (k : Type) [Field k] (d : Int) : GrLin (kV k) (kV k) d where
  fn := fun a => a
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_hom := fun _ _ _ => trivial

abbrev wX (k : Type) [Field k] : LenGrVec k := fun _ => kV k

def wS (k : Type) [Field k] : BarSDR (wX k) (wX k) where
  dX := fun _ => grLinZero _ _ 1
  i := fun _ => kId k 0
  p := fun _ => kId k 0
  h := fun _ => grLinZero _ _ (-1)
  dX_sq := fun _ _ => rfl
  dX_i := fun _ _ => rfl
  p_dX := fun _ _ => rfl
  p_i := fun _ _ => rfl
  homotopy := fun _ x => (add_zero (0 : k)).trans (add_neg_cancel (x : k)).symm
  h_sq := fun _ _ => rfl
  h_i := fun _ _ => rfl
  p_h := fun _ _ => rfl

def wδ (k : Type) [Field k] : TriMap (wX k) (wX k) 1 where
  block := fun j n _ => if j = 0 ∧ n = 2 then kId k 1 else grLinZero _ _ 1

theorem ev_wδ (k : Type) [Field k] (j n : ℕ) (y : (kV k).carrier) :
    ev (wδ k) j n y = if j = 0 ∧ n = 2 then y else 0 := by
  by_cases h : j ≤ n
  · rw [ev_le _ h]
    by_cases h2 : j = 0 ∧ n = 2
    · simp only [wδ, h2, and_self, if_true]; rfl
    · simp only [wδ, h2, if_false]; rfl
  · simp only [ev, h, dif_neg, not_false_eq_true, AddMonoidHom.zero_apply]
    rw [if_neg (by omega)]

theorem wδ_sq (k : Type) [Field k] : cmp (ev (wδ k)) (ev (wδ k)) = 0 := by
  apply tf_ext; intro j n x
  rw [cmp_apply]
  apply Finset.sum_eq_zero
  intro m _
  rw [ev_wδ, ev_wδ]
  by_cases h : m = 2
  · subst h; simp
  · simp [h]

theorem wdX_zero (k : Type) [Field k] : ev (triDiag (wS k).dX) = 0 := by
  rw [ev_triDiag, ← diagT_zero]; apply diagT_congr; intro n x; rfl

def wP (k : Type) [Field k] : StrictPert (wS k) where
  delta := wδ k
  strict_diag := fun n x => by
    rw [← ev_le _ le_rfl, ev_wδ, if_neg (by omega)]; rfl
  pert_sq := by
    rw [triEq_iff, ev_triComp, ev_triAdd, wdX_zero, zero_add, wδ_sq, ev_triZero]

theorem part4 (k : Type) [Field k] :
      ∃ (X Y : LenGrVec k) (S : BarSDR X Y) (P : StrictPert S)
        (MKS : BarAInf Y)
        (FKS : BarAInfHom MKS (perturbedAInf S P))
        (GKS : BarAInfHom (perturbedAInf S P) MKS),
        IsMinimal MKS ∧
        TriEq (triComp GKS.map FKS.map) (triId Y) ∧
        (∀ x, (MKS.b.block 0 1 (by decide)).fn x = (Y 0).zero) ∧
        (∃ x : (Y 2).carrier, (MKS.b.block 0 2 (by decide)).fn x ≠ (Y 0).zero) := by
  let MKS : BarAInf (wX k) := ⟨wδ k, by rw [triEq_iff, ev_triComp, wδ_sq, ev_triZero]⟩
  have ep : ev (perturbedAInf (wS k) (wP k)).b = ev (wδ k) := by
    show ev (triAdd (triDiag (wS k).dX) (wδ k)) = _
    rw [ev_triAdd, wdX_zero, zero_add]
  let FKS : BarAInfHom MKS (perturbedAInf (wS k) (wP k)) := ⟨triId _, by
    rw [triEq_iff, ev_triComp, ev_triComp, ep, ev_triId, id_cmp _ (low_ev _)]
    show ev (wδ k) = cmp (ev (wδ k)) idT
    rw [cmp_id _ (low_ev _)]⟩
  let GKS : BarAInfHom (perturbedAInf (wS k) (wP k)) MKS := ⟨triId _, by
    rw [triEq_iff, ev_triComp, ev_triComp, ep, ev_triId, cmp_id _ (low_ev _)]
    show cmp idT (ev (wδ k)) = ev (wδ k)
    rw [id_cmp _ (low_ev _)]⟩
  refine ⟨wX k, wX k, wS k, wP k, MKS, FKS, GKS, ?_, ?_, ?_, ?_⟩
  · intro n x
    show ((wδ k).block n n le_rfl).fn x = 0
    rw [← ev_le _ le_rfl, ev_wδ, if_neg (by omega)]
  · rw [triEq_iff, ev_triComp, ev_triId, id_cmp _ low_idT]
  · intro x
    show ((wδ k).block 0 1 (by decide)).fn x = 0
    rw [← ev_le _ (by decide), ev_wδ, if_neg (by omega)]
  · refine ⟨(1 : k), ?_⟩
    show ((wδ k).block 0 2 (by decide)).fn (1 : k) ≠ (0 : k)
    exact (one_ne_zero : (1 : k) ≠ 0)

end OMA.X130848

open OMA.X130848 in
theorem OMA.solution : type_of% @OMA.S_mo_130848.main :=
  ⟨fun _ _ _ _ A B F hD => part1 A B F hD,
   fun _ _ _ _ A MK MKS FK GKS hD => part2 A MK MKS FK GKS hD,
   fun _ _ _ _ S P => part3 S P,
   fun k _ => part4 k⟩
