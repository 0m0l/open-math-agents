import OMAStatements.S_mo_286269
import Mathlib

open OMA.S_mo_286269
namespace Dy
noncomputable section

def Good (a : ℕ → ℤ) (r : ℝ) := ∀ m : ℕ, |(a m : ℝ) - r * 2^m| ≤ 1

lemma castAbs (x : ℤ) (k : ℕ) : x.natAbs ≤ k ↔ |(x : ℝ)| ≤ k := by
  exact_mod_cast (show x.natAbs ≤ k ↔ |x| ≤ (k : ℤ) by rw [abs_le]; omega)

lemma cross (a : ℕ → ℤ) (m k : ℕ) :
    (a m * 2^k - a k * 2^m).natAbs ≤ 2^k + 2^m ↔
    ((a m : ℝ)-1)/2^m ≤ ((a k : ℝ)+1)/2^k ∧
    ((a k : ℝ)-1)/2^k ≤ ((a m : ℝ)+1)/2^m := by
  rw [castAbs, abs_le, div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

def val (x : CReal) := sSup (Set.range fun m : ℕ => ((x.approx m : ℝ)-1)/2^m)

lemma good (x : CReal) : Good x.approx (val x) := by
  intro m
  have u : ∀ b ∈ Set.range (fun j : ℕ => ((x.approx j : ℝ)-1)/2^j),
      b ≤ ((x.approx m : ℝ)+1)/2^m := by
    rintro _ ⟨j,rfl⟩
    exact ((cross _ _ _).mp (x.cauchy j m)).1
  have h : val x ≤ _ := csSup_le (Set.range_nonempty _) u
  have g : ((x.approx m : ℝ)-1)/2^m ≤ val x :=
    le_csSup ⟨_,u⟩ (Set.mem_range_self m)
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)] at g
  rw [abs_le]
  constructor <;> linarith

lemma bound {a b : ℝ} (h : ∀ m : ℕ, a * 2^m ≤ b * 2^m + 4) : a ≤ b := by
  by_contra! e
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (4/(a-b)) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ (by linarith)] at hm
  nlinarith [h m]

lemma order (x y : CReal) : CReal.Le x y ↔ val x ≤ val y := by
  constructor
  · intro h
    apply bound
    intro m
    have e : x.approx m - y.approx m < 3 := lt_of_not_ge fun g => h ⟨m,g⟩
    have g : (x.approx m : ℝ) - y.approx m ≤ 2 := by
      exact_mod_cast (show x.approx m - y.approx m ≤ 2 by omega)
    linarith [(abs_le.mp (good x m)).1,(abs_le.mp (good y m)).2]
  · rintro h ⟨m,g⟩
    have e : (3:ℝ) ≤ x.approx m - (y.approx m : ℝ) := by exact_mod_cast g
    nlinarith [(abs_le.mp (good x m)).2,(abs_le.mp (good y m)).1,
      mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^m)]

lemma equiv (x y : CReal) : CReal.Equiv x y ↔ val x = val y := by
  rw [le_antisymm_iff, ← order, ← order]
  unfold CReal.Le CReal.Lt CReal.Equiv
  push Not
  constructor
  · intro h
    constructor <;> intro m <;> specialize h m <;> omega
  · rintro ⟨h,g⟩ m
    specialize h m
    specialize g m
    omega

lemma unique {x : CReal} {r : ℝ} (h : Good x.approx r) : val x = r := by
  apply le_antisymm <;> apply bound <;> intro m <;>
    linarith [(abs_le.mp (good x m)).1,(abs_le.mp (good x m)).2,
      (abs_le.mp (h m)).1,(abs_le.mp (h m)).2]

lemma vz : val CReal.zero = 0 := unique (by intro m; simp [CReal.zero])
lemma vo : val CReal.one = 1 := unique (by intro m; simp [CReal.one])

lemma rangeU (x : UnitInterval) : val x.val ∈ Set.Icc (0:ℝ) 1 :=
  ⟨vz ▸ (order _ _).mp x.lo, vo ▸ (order _ _).mp x.hi⟩

def unit (a : ℕ → ℤ) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (h : Good a r) :
    {x : UnitInterval // x.val.approx = a ∧ val x.val = r} := by
  let x : CReal := ⟨a, by
    intro m k
    rw [cross]
    have b (j : ℕ) : ((a j : ℝ)-1)/2^j ≤ r ∧ r ≤ ((a j : ℝ)+1)/2^j := by
      rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
      constructor <;> linarith [(abs_le.mp (h j)).1,(abs_le.mp (h j)).2]
    exact ⟨(b m).1.trans (b k).2,(b k).1.trans (b m).2⟩⟩
  have e : val x = r := unique h
  exact ⟨⟨x, (order _ _).mpr (by rw [vz,e]; exact hr.1),
    (order _ _).mpr (by rw [vo,e]; exact hr.2)⟩, rfl, e⟩

lemma ns (f : ℕ → UnitInterval) (h : IsSurjectiveOnUnitInterval f) : False := by
  have hc : (Set.Icc (0:ℝ) 1).Countable := by
    apply (Set.countable_range (fun i => val (f i).val)).mono
    intro r hr
    let x := unit (fun j => ⌊r * 2^j⌋) r hr (by
      intro m
      rw [abs_le]
      dsimp
      constructor <;> linarith [Int.floor_le (r*2^m),Int.lt_floor_add_one (r*2^m)])
    obtain ⟨i,hi⟩ := h x.1
    exact ⟨i, ((equiv _ _).mp hi).trans x.2.2⟩
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real zero_lt_one] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

lemma close (d : ℕ) (x y : CReal) :
    CReal.Close d x y ↔ |val x - val y| * 2^d ≤ 1 := by
  have aux (k : ℕ) :
      |((x.approx (k+d) : ℝ) - y.approx (k+d)) - (val x - val y)*2^(k+d)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (good x (k+d))).1,(abs_le.mp (good x (k+d))).2,
      (abs_le.mp (good y (k+d))).1,(abs_le.mp (good y (k+d))).2]
  unfold CReal.Close
  simp only [castAbs, Int.cast_sub, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have e (k : ℕ) : |val x - val y| * 2^d * 2^k = |(val x-val y)*2^(k+d)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^(k+d)), pow_add]; ring
  constructor
  · intro h
    apply bound
    intro k
    rw [e, abs_le]
    constructor <;> linarith [(abs_le.mp (aux k)).1,(abs_le.mp (aux k)).2,
      (abs_le.mp (h k)).1,(abs_le.mp (h k)).2]
  · intro h k
    have g := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^k)
    rw [e,abs_le] at g
    rw [abs_le]
    constructor <;> linarith [g.1,g.2,(abs_le.mp (aux k)).1,(abs_le.mp (aux k)).2]

def clip (x a : ℝ) := min a (max 0 x)

lemma lip (x y a : ℝ) : |clip x a - clip y a| ≤ |x-y| := by
  unfold clip
  rw [abs_le]
  have u := le_abs_self (x-y)
  have v := neg_le_abs (x-y)
  grind

lemma cmem (x : ℝ) : clip x 1 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

lemma cid {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : clip x 1 = x := by
  rw [clip,max_eq_right h.1,min_eq_right h.2]

lemma endpoint {x s : ℝ} (h : clip (x+s) 1 = x) :
    (0 < s → x = 1) ∧ (s < 0 → x = 0) := by
  simp only [clip,min_def,max_def] at h
  split_ifs at h <;> constructor <;> intro <;> linarith

variable {n : ℕ}

def shift (s : ℝ) (f : UnitInterval → UnitInterval)
    (hf : ∀ x, val (f x).val = clip (val x.val+s) 1) : ContEnd n where
  toFun x i := f (x i)
  respects x y h i := by
    rw [equiv,hf,hf,(equiv _ _).mp (h i)]
  ucont d := by
    refine ⟨d,fun x y h i => ?_⟩
    rw [close,hf,hf]
    apply le_trans _ ((close _ _ _).mp (h i))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using lip (val (x i).val+s) (val (y i).val+s) 1

def point (x : ℝ) : {u : UnitInterval // val u.val = clip x 1} := by
  let a := unit (fun j => ⌊clip x 1 * 2^j⌋) _ (cmem x) (by
    intro m
    rw [abs_le]
    dsimp
    constructor <;> linarith [Int.floor_le (clip x 1*2^m),Int.lt_floor_add_one (clip x 1*2^m)])
  exact ⟨a.1,a.2.2⟩

def move (s : ℝ) : ContEnd n :=
  shift s (fun x => (point (val x.val+s)).1) fun _ => (point _).2

lemma mv (s : ℝ) (x : Cube n) (i : Fin n) :
    val ((move s).toFun x i).val = clip (val (x i).val+s) 1 := (point _).2

lemma nc (hn : 0 < n) (F : ContinuousFixSelector n) : False := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨d,h⟩ := F.cont (move 0) 2
  have a (s : ℝ) (hs : |s| *2^d ≤ 1) :
      |val (F.fix (move 0) i).val - val (F.fix (move s) i).val| * 2^2 ≤ 1 := by
    apply (close _ _ _).mp
    apply h
    intro x j
    rw [close,mv,mv]
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using lip (val (x j).val+0) (val (x j).val+s) 1
  have b (s : ℝ) := (equiv _ _).mp (F.isFix (move s) i)
  simp only [mv] at b
  let t : ℝ := (2^d : ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have u : |t| *2^d = 1 := by rw [abs_of_pos ht]; exact inv_mul_cancel₀ (by positivity)
  have p := a t u.le
  have q := a (-t) (by rw [abs_neg,u])
  rw [(endpoint (b t)).1 ht] at p
  rw [(endpoint (b (-t))).2 (by linarith)] at q
  linarith [(abs_le.mp (show |val (F.fix (move 0) i).val - 1| ≤ 1/4 by linarith)).1,
    le_abs_self (val (F.fix (move 0) i).val - 0)]

end
end Dy
namespace Machine

lemma root (s b a k : ℕ) (hb : b ≤ s) (ha : a ≤ s) (hk : s ≤ a+k) :
    triRootAux k a (s*(s+1)/2+b) = s := by
  induction k generalizing a with
  | zero => simp [triRootAux, show a = s by omega]
  | succ k ih =>
    rw [triRootAux]
    split
    · apply ih
      · by_contra! h
        have : a = s := by omega
        subst a
        have eq : (s+1)*(s+2) = s*(s+1)+2*s+2 := by ring
        omega
      · omega
    · by_contra h
      have g := Nat.div_le_div_right (c := 2)
        (Nat.mul_le_mul (show a+1 ≤ s by omega) (show a+2 ≤ s+1 by omega))
      omega

lemma up (a b : ℕ) : unpairNat (pairNat a b) = (a,b) := by
  have g : a+b ≤ (a+b)*(a+b+1)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    nlinarith [Nat.le_mul_self (a+b)]
  unfold unpairNat pairNat
  rw [root (a+b) b 0 _ (by omega) (by omega) (by omega)]
  simp

lemma big (a b : ℕ) : a ≤ pairNat a b ∧ b ≤ pairNat a b := by
  unfold pairNat
  have g : a+b ≤ (a+b)*(a+b+1)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    nlinarith [Nat.le_mul_self (a+b)]
  omega

def enc : RecCode → ℕ
  | .const k => pairNat 0 k
  | .id => pairNat 1 0
  | .fst => pairNat 2 0
  | .snd => pairNat 3 0
  | .pair f g => pairNat 4 (pairNat (enc f) (enc g))
  | .add => pairNat 5 0
  | .sub => pairNat 6 0
  | .mul => pairNat 7 0
  | .div2 => pairNat 8 0
  | .mod2 => pairNat 9 0
  | .pow2 => pairNat 10 0
  | .ifZero f g => pairNat 11 (pairNat (enc f) (enc g))
  | .comp f g => pairNat 12 (pairNat (enc f) (enc g))
  | .primRec f g => pairNat 13 (pairNat (enc f) (enc g))
  | .min p => pairNat 14 (enc p)
  | .stepSim => pairNat 15 0

lemma deep (t b : ℕ) (ht : 0 < t) : b < pairNat t b := by
  unfold pairNat
  have : 1 ≤ (t+b)*(t+b+1)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    nlinarith
  omega

lemma small {a b k : ℕ} (h : pairNat a b < k+1) : a ≤ k ∧ b ≤ k := by
  have := big a b
  omega

lemma decode (c : RecCode) (k : ℕ) (h : enc c ≤ k) :
    decodeCodeAux (k+1) (enc c) = c := by
  induction c generalizing k <;> simp only [enc,decodeCodeAux,up] at *
  all_goals
    have d := h
    apply lt_of_lt_of_le (deep _ _ (by decide)) at d
    cases k with
    | zero => omega
    | succ k =>
      try obtain ⟨l,r⟩ := small d
      congr 1 <;> (first | apply_assumption) <;>
        omega

lemma dec (c : RecCode) : decodeCode (enc c) = c := decode c _ le_rfl

set_option maxHeartbeats 1500000 in
lemma stable (k : ℕ) :
    (∀ c x v, eval c x k = some v → eval c x (k+1) = some v) ∧
    (∀ c x j v, evalMin c x j k = some v → evalMin c x j (k+1) = some v) := by
  induction k with
  | zero => simp [eval,evalMin]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · intro c x v h
      cases c <;> rw [eval] at h ⊢ <;> try exact h
      case pair f g =>
        split at h <;> try contradiction
        rename_i e l
        rw [a _ _ _ e,a _ _ _ l]
        exact h
      case comp g f =>
        split at h <;> try contradiction
        rename_i e
        rw [a _ _ _ e]
        exact a _ _ _ h
      case ifZero =>
        simp only at h ⊢
        split at h <;> rename_i e <;> simp only [e, ↓reduceIte] <;> exact a _ _ _ h
      case primRec =>
        simp only at h ⊢
        cases e : (unpairNat x).2 <;> rw [e] at h
        · exact a _ _ _ h
        · dsimp only at h ⊢
          split at h <;> try contradiction
          rename_i l
          rw [a _ _ _ l]
          exact a _ _ _ h
      case min => exact b _ _ _ _ h
      case stepSim =>
        simp only at h ⊢
        split at h <;> try contradiction
        rw [dif_pos (by omega)]
        exact h
    · intro c x j v h
      rw [evalMin] at h ⊢
      split at h <;> first | contradiction | skip
      all_goals rename_i e; rw [a _ _ _ e]; first | exact h | exact b _ _ _ _ h

def Run (c : RecCode) (x v : ℕ) := ∃ k, eval c x k = some v

lemma more {c : RecCode} {x k v j : ℕ} (h : eval c x k = some v) (e : k ≤ j) :
    eval c x j = some v := by
  induction e with
  | refl => exact h
  | step _ ih => exact (stable _).1 _ _ _ ih

lemma det {c : RecCode} {x u v : ℕ} (a : Run c x u) (b : Run c x v) : u = v := by
  obtain ⟨k,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact Option.some.inj ((more h (le_max_left k j)).symm.trans (more g (le_max_right k j)))

variable {α : Type} {X A B : α → ℕ}

def C (X A : α → ℕ) := ∃ c, ∀ w, Run c (X w) (A w)

lemma ident (X : α → ℕ) : C X X :=
  ⟨.id, fun _ => ⟨1,by rw [eval]⟩⟩

lemma con (k : ℕ) : C X (fun _ => k) :=
  ⟨.const k, fun _ => ⟨1,by rw [eval]⟩⟩

lemma C.use (a : C X A) (c : RecCode) (h : ∀ w, Run c (A w) (B w)) : C X B := by
  obtain ⟨f,hf⟩ := a
  refine ⟨.comp c f,fun w => ?_⟩
  obtain ⟨k,hk⟩ := hf w
  obtain ⟨j,hj⟩ := h w
  refine ⟨max k j + 1,?_⟩
  rw [eval,more hk (le_max_left k j)]
  exact more hj (le_max_right k j)

lemma C.p (a : C X A) (b : C X B) : C X (fun w => pairNat (A w) (B w)) := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  refine ⟨.pair f g,fun w => ?_⟩
  obtain ⟨k,hk⟩ := hf w
  obtain ⟨j,hj⟩ := hg w
  refine ⟨max k j + 1,?_⟩
  rw [eval,more hk (le_max_left k j),more hj (le_max_right k j)]

lemma C.l (a : C X (fun w => pairNat (A w) (B w))) : C X A :=
  a.use .fst fun _ => ⟨1,by rw [eval,up]⟩
lemma C.r (a : C X (fun w => pairNat (A w) (B w))) : C X B :=
  a.use .snd fun _ => ⟨1,by rw [eval,up]⟩
lemma C.add (a : C X A) (b : C X B) : C X (fun w => A w + B w) :=
  (a.p b).use .add fun _ => ⟨1,by rw [eval,up]⟩
lemma C.sub (a : C X A) (b : C X B) : C X (fun w => A w - B w) :=
  (a.p b).use .sub fun _ => ⟨1,by rw [eval,up]⟩
lemma C.mul (a : C X A) (b : C X B) : C X (fun w => A w * B w) :=
  (a.p b).use .mul fun _ => ⟨1,by rw [eval,up]⟩

lemma C.half (a : C X A) : C X (fun w => A w / 2) :=
  a.use .div2 fun _ => ⟨1,by rw [eval]⟩
lemma C.pow (a : C X A) : C X (fun w => 2 ^ A w) :=
  a.use .pow2 fun _ => ⟨1,by rw [eval]⟩

lemma C.test {D : α → ℕ} (d : C X D) (a : C X A) (b : C X B) :
    C X (fun w => if D w = 0 then A w else B w) := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  apply (d.p (ident X)).use (.ifZero f g)
  intro w
  split
  · obtain ⟨k,h⟩ := hf w
    exact ⟨k+1,by simp [eval,up, *]⟩
  · obtain ⟨k,h⟩ := hg w
    exact ⟨k+1,by simp [eval,up, *]⟩

def sim (e x k : ℕ) := match eval (decodeCode e) x k with
  | none => 0
  | some v => v+1

lemma C.simulate {K : α → ℕ} (a : C X A) (b : C X B) (k : C X K) :
    C X (fun w => sim (A w) (B w) (K w)) := by
  apply (a.p (b.p k)).use .stepSim
  intro w
  refine ⟨K w + 1,?_⟩
  simp [eval,up,sim]
  cases eval (decodeCode (A w)) (B w) (K w) <;> rfl

lemma minimum {p : RecCode} {x t : ℕ} (h : Run p (pairNat x t) 0)
    (g : ∀ j < t, ∃ v, Run p (pairNat x j) (v+1)) : Run (.min p) x t := by
  suffices ∀ d j : ℕ, j+d = t → ∃ k, evalMin p x j k = some t by
    obtain ⟨k,hk⟩ := this t 0 (by omega)
    exact ⟨k+1,by rw [eval]; exact hk⟩
  intro d
  induction d with
  | zero =>
    intro j e
    simp at e
    subst j
    obtain ⟨k,hk⟩ := h
    exact ⟨k+1,by rw [evalMin,hk]⟩
  | succ d ih =>
    intro j e
    obtain ⟨v,k,hk⟩ := g j (by omega)
    obtain ⟨l,hl⟩ := ih (j+1) (by omega)
    have ext (m : ℕ) (hm : l ≤ m) : evalMin p x (j+1) m = some t := by
      induction hm with
      | refl => exact hl
      | step _ i => exact (stable _).2 _ _ _ _ i
    refine ⟨max k l+1,?_⟩
    rw [evalMin,more hk (le_max_left k l)]
    exact ext _ (le_max_right k l)

lemma search (P : α → ℕ → ℕ) (T : α → ℕ)
    (p : C (fun w : α × ℕ => pairNat (X w.1) w.2) (fun w => P w.1 w.2))
    (h : ∀ w, P w (T w) = 0) (g : ∀ w j, j < T w → P w j ≠ 0) : C X T := by
  obtain ⟨c,hc⟩ := p
  refine ⟨.min c,fun w => minimum ?_ ?_⟩
  · rw [← h w]
    exact hc (w,T w)
  · intro j hj
    refine ⟨P w j - 1,?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (g w j hj))]
    exact hc (w,j)

lemma C.univ {V : α → ℕ} (a : C X A) (b : C X B)
    (h : ∀ w, Run (decodeCode (A w)) (B w) (V w)) : C X V := by
  let T := fun w => Nat.find (h w)
  have st (w) : eval (decodeCode (A w)) (B w) (T w) = some (V w) := Nat.find_spec (h w)
  have ct : C X T := by
    apply search (fun w j => if sim (A w) (B w) j = 0 then 1 else 0)
    · let q := ident (fun w : α × ℕ => pairNat (X w.1) w.2)
      obtain ⟨f,hf⟩ := a
      obtain ⟨g,hg⟩ := b
      exact ((q.l.use (B := fun w => A w.1) f (fun w => hf w.1)).simulate
        (q.l.use g (fun w => hg w.1)) q.r).test (con _) (con _)
    · intro w
      simp [sim,st]
    · intro w j hj
      have e : eval (decodeCode (A w)) (B w) j = none := by
        cases eq : eval (decodeCode (A w)) (B w) j with
        | none => rfl
        | some v =>
          have u : v = V w := det ⟨j,eq⟩ (h w)
          subst v
          exact False.elim (Nat.find_min (h w) hj eq)
      simp [sim,e]
  simpa [sim,st] using (a.simulate b ct).sub (con 1)

def stop (e m j : ℕ) := if sim e e j = 0 then m+2-j else 0
lemma existsStop (e m : ℕ) : ∃ j, stop e m j = 0 := ⟨m+2,by simp [stop]⟩
def time (e m : ℕ) := Nat.find (existsStop e m)

lemma C.timeC (a : C X A) (b : C X B) : C X (fun w => time (A w) (B w)) := by
  apply search (fun w j => stop (A w) (B w) j)
  · let q := ident (fun w : α × ℕ => pairNat (X w.1) w.2)
    obtain ⟨f,hf⟩ := a
    obtain ⟨g,hg⟩ := b
    have u : C _ (fun w : α × ℕ => A w.1) := q.l.use f (fun w => hf w.1)
    have v : C (fun w : α × ℕ => pairNat (X w.1) w.2) (fun w => B w.1) :=
      q.l.use g (fun w => hg w.1)
    exact (u.simulate u q.r).test ((v.add (con 2)).sub q.r) (con 0)
  · exact fun _ => Nat.find_spec (existsStop _ _)
  · exact fun _ _ h => Nat.find_min (existsStop _ _) h

def raw (a m t v : ℕ) :=
  let d := if v = 0 then 0 else 2^(m+2-t)
  let z := if v-17 = 0 then a/2+d else a/2-d
  let r := (z+2)/2/2
  2 * (r - (r - 2^m))

def out (e m a : ℕ) := raw a m (time e m) (sim e e (time e m))

lemma C.outC {M : α → ℕ} (a : C X A) (b : C X B) (m : C X M) :
    C X (fun w => out (A w) (M w) (B w)) := by
  have t := a.timeC m
  have v := a.simulate a t
  have d := v.test (con 0) (((m.add (con 2)).sub t).pow)
  have z := (v.sub (con 17)).test (b.half.add d) (b.half.sub d)
  have r := (z.add (con 2)).half.half
  exact (con 2).mul (r.sub (r.sub m.pow))

def spec (c : RecCode) (k : ℕ) := RecCode.comp c (.pair (.const k) .id)

lemma specializeRun {c : RecCode} {k x y : ℕ} (h : Run c (pairNat k x) y) :
    Run (decodeCode (enc (spec c k))) x y := by
  rw [dec]
  obtain ⟨j,hj⟩ := h
  refine ⟨j+2+1,?_⟩
  have e : eval (.pair (.const k) .id) x (j+2) = some (pairNat k x) := by
    rw [eval]; simp only [eval]
  rw [spec,eval,e]
  exact more hj (by omega)

lemma C.specC (c : RecCode) (a : C X A) : C X (fun w => enc (spec c (A w))) := by
  simp only [spec,enc]
  exact (con 12).p ((con (enc c)).p ((con 4).p (((con 0).p a).p (con _))))

end Machine

namespace Dy
open Machine
noncomputable section

def sign (v : ℕ) : ℤ := if v-17 = 0 then 1 else -1
def delta (m t v : ℕ) : ℤ := sign v * (if v = 0 then 0 else (2:ℤ)^(m+2-t))

def Found (e : ℕ) := ∃ j, sim e e j ≠ 0

open Classical in
def amount (e : ℕ) : ℝ :=
  if h : Found e then (sign (sim e e (Nat.find h)) : ℝ) / 2^(Nat.find h) else 0

lemma shiftError (e m : ℕ) :
    |(delta m (time e m) (sim e e (time e m)) : ℝ) - amount e * 2^(m+2)| ≤ 1 := by
  classical
  by_cases h : Found e
  · rw [amount,dif_pos h]
    let t := Nat.find h
    have ht : sim e e t ≠ 0 := Nat.find_spec h
    by_cases g : t ≤ m+2
    · have eq : time e m = t := by
        apply le_antisymm
        · exact Nat.find_min' (existsStop e m) (by simp [stop,ht])
        · by_contra! l
          have u : sim e e (time e m) = 0 := by
            by_contra ne
            exact Nat.find_min h l ne
          have v : stop e m (time e m) = 0 := Nat.find_spec (existsStop e m)
          rw [stop,if_pos u] at v
          omega
      rw [eq,delta,if_neg ht]
      push_cast
      change |(sign (sim e e t) : ℝ) * 2^(m+2-t) - (sign (sim e e t) : ℝ) / 2^t * 2^(m+2)| ≤ 1
      rw [pow_sub₀ _ (by norm_num) g]
      field_simp
      ring_nf
      simp
    · have l : time e m ≤ m+2 := Nat.find_min' (existsStop e m) (by simp [stop])
      have u : sim e e (time e m) = 0 := by
        by_contra ne
        exact Nat.find_min h (show time e m < t by omega) ne
      rw [delta,if_pos u,mul_zero,Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_div]
      have a : |(sign (sim e e (Nat.find h)) : ℝ)| = 1 := by unfold sign; split <;> norm_num
      rw [a,abs_of_pos (by positivity),abs_of_pos (by positivity),div_mul_eq_mul_div,
        one_mul,div_le_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by norm_num) (le_of_not_ge g)
  · have u : sim e e (time e m) = 0 := by
      by_contra ne
      exact h ⟨_,ne⟩
    simp [amount,h,delta,u]

def digit (e : ℕ) (x : UnitInterval) (m : ℕ) : ℤ :=
  (out e m (encodeInt (x.val.approx (m+2))) / 2 : ℕ)

lemma halfError (x : UnitInterval) (m : ℕ) :
    |((encodeInt (x.val.approx m)/2 : ℕ) : ℝ) - val x.val * 2^m| ≤ 1 := by
  have g := good x.val m
  have l := mul_nonneg (rangeU x).1 (by positivity : (0:ℝ) ≤ 2^m)
  cases eq : x.val.approx m with
  | ofNat a => simpa [eq,encodeInt] using g
  | negSucc a =>
    rw [eq] at g
    simp only [Int.cast_negSucc] at g
    push_cast at g
    have z : a = 0 := by
      have : (a : ℝ) ≤ 0 := by linarith [(abs_le.mp g).1]
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst a
    norm_num [encodeInt] at g ⊢
    rw [abs_of_nonneg (rangeU x).1]
    linarith [(abs_le.mp g).1]

lemma rawEq (a m t v : ℕ) :
    ((raw a m t v / 2 : ℕ) : ℤ) =
      min (2^m : ℤ) (max 0 (((a/2 : ℕ) + delta m t v + 2 : ℤ) / 4)) := by
  have h (m : ℕ) : (2:ℤ)^m = ↑((2:ℕ)^m) := by simp
  have cut (r b : ℕ) : ((r - (r-b) : ℕ) : ℤ) = min (b : ℤ) (max 0 (r : ℤ)) := by
    rw [max_eq_right (by omega)]
    rcases le_total b r with u|u
    · rw [min_eq_left (by omega)]; omega
    · rw [min_eq_right (by omega)]; omega
  unfold raw delta sign
  dsimp only
  split_ifs <;> simp only [one_mul,neg_mul,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    h, cut] <;> congr 1 <;> omega

lemma rounded (z : ℤ) (r : ℝ) (h : |(z : ℝ)-r*4| ≤ 2) :
    |(((z+2)/4 : ℤ) : ℝ)-r| ≤ 1 := by
  have a : (4:ℝ) * (((z+2)/4 : ℤ) : ℝ) ≤ z+2 := by
    exact_mod_cast (show 4*((z+2)/4) ≤ z+2 by omega)
  have b : (z:ℝ)-1 ≤ 4 * (((z+2)/4 : ℤ) : ℝ) := by
    exact_mod_cast (show z-1 ≤ 4*((z+2)/4) by omega)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

lemma digits (e : ℕ) (x : UnitInterval) :
    Good (digit e x) (clip (val x.val + amount e) 1) := by
  intro m
  have scale (r : ℝ) : clip r 1 * 2^m = clip (r*2^m) (2^m) := by
    unfold clip
    rw [min_mul_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity),
      zero_mul,one_mul]
  rw [digit,out,rawEq,scale]
  simp only [Int.cast_min, Int.cast_max,Int.cast_pow,Int.cast_ofNat,Int.cast_zero]
  apply le_trans (lip _ _ _)
  apply rounded
  rw [Int.cast_add,Int.cast_natCast]
  have a := halfError x (m+2)
  have b := shiftError e m
  rw [pow_add] at a b
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

def shifted (e : ℕ) (x : UnitInterval) :=
  unit (digit e x) _ (cmem _) (digits e x)

def mapE {n : ℕ} (e : ℕ) : ContEnd n :=
  shift (amount e) (fun x => (shifted e x).1) (fun x => (shifted e x).2.2)

lemma encoded (e m : ℕ) (x : UnitInterval) :
    encodeInt ((shifted e x).1.val.approx m) = out e m (encodeInt (x.val.approx (m+2))) := by
  rw [(shifted e x).2.1,digit]
  change 2 * (_ / 2) = _
  unfold out raw
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

structure Request (n : ℕ) where
  e : ℕ
  c : ℕ
  x : Cube n
  hx : RealizesCube n c x
  i : Fin n
  m : ℕ

variable {n : ℕ}

lemma wrapper (n : ℕ) :
    C (fun w : Request n => pairNat (pairNat w.e w.c) (pairNat w.i.val w.m))
      (fun w => encodeInt (((mapE w.e).toFun w.x w.i).val.approx w.m)) := by
  let X := fun w : Request n => pairNat (pairNat w.e w.c) (pairNat w.i.val w.m)
  have q := ident X
  change C X (fun w => encodeInt ((shifted w.e (w.x w.i)).1.val.approx w.m))
  simp only [encoded]
  exact q.l.l.outC (q.l.r.univ (q.r.l.p (q.r.r.add (con 2)))
    (fun w => w.hx w.i (w.m+2))) q.r.r

lemma family (n : ℕ) : ∃ f : ℕ → ℕ, C id f ∧ ∀ e, RealizesEnd n (f e) (mapE e) := by
  obtain ⟨p,hp⟩ := wrapper n
  obtain ⟨q,hq⟩ := (ident (fun z : ℕ × ℕ => pairNat z.1 z.2)).specC p
  refine ⟨fun e => enc (spec q e), (ident id).specC q, ?_⟩
  intro e x c hc
  refine ⟨enc (spec p (pairNat e c)), specializeRun (hq (e,c)), ?_⟩
  intro i m
  exact specializeRun (hp ⟨e,c,x,hc,i,m⟩)

lemma diagonal (e v : ℕ) (h : Run (decodeCode e) e v) :
    (v ≤ 16 → 0 < amount e) ∧ (16 < v → amount e < 0) := by
  classical
  have he : Found e := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,by simp [sim,hj]⟩
  have a : sim e e (Nat.find he) = v+1 := by
    have g : sim e e (Nat.find he) ≠ 0 := Nat.find_spec he
    cases eq : eval (decodeCode e) e (Nat.find he) with
    | none => exfalso; apply g; rw [sim,eq]
    | some u =>
      have d : u = v := det ⟨_,eq⟩ h
      rw [sim,eq,d]
  rw [amount,dif_pos he,a,sign]
  constructor
  · intro l
    rw [if_pos (by omega)]
    positivity
  · intro l
    rw [if_neg (by omega)]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma impossible (e : ℕ) (x : UnitInterval) (h : clip (val x.val + amount e) 1 = val x.val)
    (r : Run (decodeCode e) e (encodeInt (x.val.approx 4))) : False := by
  have a := diagonal _ _ r
  have b := good x.val 4
  rcases le_or_gt (encodeInt (x.val.approx 4)) 16 with l|l
  · rw [(endpoint h).1 (a.1 l)] at b
    have g : (15:ℝ) ≤ x.val.approx 4 := by linarith [(abs_le.mp b).1]
    have u : 15 ≤ x.val.approx 4 := by exact_mod_cast g
    generalize x.val.approx 4 = z at l u
    cases z <;> simp [encodeInt] at l u <;> omega
  · rw [(endpoint h).2 (a.2 l)] at b
    have g : |(x.val.approx 4 : ℝ)| ≤ 1 := by simpa using b
    have u : (x.val.approx 4).natAbs ≤ 1 := (castAbs _ _).mpr (by simpa using g)
    generalize x.val.approx 4 = z at l u
    cases z <;> simp [encodeInt] at l u <;> omega

lemma neff (hn : 0 < n) (F : EffFixSelector n) : False := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨f,hf,hr⟩ := family n
  choose c x hc hx he using fun e => F.realizes (mapE e) (f e) (hr e)
  have u : C id c := hf.use F.tracker hc
  have v : C id (fun e => encodeInt ((x e i).val.approx 4)) :=
    u.univ (con (pairNat i.val 4)) (fun e => hx e i 4)
  obtain ⟨p,hp⟩ := v
  let e := enc p
  have a := (equiv _ _).mp (he e i)
  change val (shifted e (x e i)).1.val = _ at a
  rw [(shifted e (x e i)).2.2] at a
  apply impossible e (x e i) a
  rw [show decodeCode e = p from dec p]
  exact hp e

end
end Dy

theorem OMA.solution : type_of% @OMA.S_mo_286269.main := by
  refine ⟨Dy.ns, ?_, ?_, ?_, ?_⟩
  · intro f h
    apply Dy.ns (fun i => f i 0)
    intro x
    obtain ⟨k,hk⟩ := h (fun _ => x)
    exact ⟨k,hk 0⟩
  · rintro n hn ⟨F⟩
    exact Dy.nc hn F
  · rintro n hn ⟨F⟩
    exact Dy.neff hn F
  · intro n hn h t _ _
    rw [Dy.order,Dy.order]
    exact le_total _ _
