import OMAStatements.S_mo_453352
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic
open OMA.S_mo_453352 Set Order
namespace OMA_Helpers
noncomputable section
abbrev O := Ordinal.{0}

variable {L K : RealLang} {n m : ℕ}

structure Inc (L K : RealLang) : Prop where
  a : L.hasAdd = true → K.hasAdd = true
  b : L.hasMul = true → K.hasMul = true
  c : L.hasExp = true → K.hasExp = true

def rt (h : Inc L K) (f : Fin n → Fin m) : RTerm L n → RTerm K m
  | .var i => .var (f i)
  | .add p x y => .add (h.a p) (rt h f x) (rt h f y)
  | .mul p x y => .mul (h.b p) (rt h f x) (rt h f y)
  | .exp p x => .exp (h.c p) (rt h f x)

def rf (h : Inc L K) : ∀ {n m}, (Fin n → Fin m) → RFormula L n → RFormula K m
  | _, _, f, .eq x y => .eq (rt h f x) (rt h f y)
  | _, _, f, .lt x y => .lt (rt h f x) (rt h f y)
  | _, _, f, .predU x => .predU (rt h f x)
  | _, _, f, .neg p => .neg (rf h f p)
  | _, _, f, .and p q => .and (rf h f p) (rf h f q)
  | _, m, f, .ex p => .ex (rf h (Fin.snoc (fun i => (f i).castSucc) (Fin.last m)) p)

lemma ert (h : Inc L K) (f : Fin n → Fin m) (t : RTerm L n) (e : Fin m → ℝ) :
    evalTerm (rt h f t) e = evalTerm t (e ∘ f) := by
  induction t <;> simp_all [rt, evalTerm]

lemma erf (h : Inc L K) (A : Set ℝ) (p : RFormula L n) (f : Fin n → Fin m) (e : Fin m → ℝ) :
    Satisfies A (rf h f p) e ↔ Satisfies A p (e ∘ f) := by
  induction p generalizing m with
  | ex p ih =>
    simp only [rf, Satisfies]
    apply exists_congr
    intro x
    rw [ih]
    apply iff_of_eq
    apply congrArg (Satisfies A p)
    funext i
    cases i using Fin.lastCases <;> simp
  | _ => simp_all [rf, Satisfies, ert]

abbrev Func := O → O

lemma promote (h : Inc L K) {F : Func} (H : IsOrdinator L F) : IsOrdinator K F := by
  obtain ⟨p,C,hC,hp⟩ := H
  refine ⟨rf h id p,C,hC,fun a ha A hA => ?_⟩
  have he : definableSet (rf h id p) A = definableSet p A :=
    Set.ext fun _ => erf h A p id _
  rw [he]
  exact hp a ha A hA

lemma oa : Inc .ord .add := by constructor <;> decide
lemma ar : Inc .add .ring := by constructor <;> decide
lemma re : Inc .ring .exp := by constructor <;> decide

variable {X : Type} {e : X → Fin n → ℝ} {x y : X → ℝ}
  {P Q : Set ℝ → X → Prop}

def V (e : X → Fin n → ℝ) (x : X → ℝ) := ∃ i, ∀ t, e t i = x t
def D (L : RealLang) (e : X → Fin n → ℝ) (P : Set ℝ → X → Prop) :=
  ∃ p : RFormula L n, ∀ A t, Satisfies A p (e t) ↔ P A t

def extE (e : X → Fin n → ℝ) (t : X × ℝ) : Fin (n+1) → ℝ := Fin.snoc (e t.1) t.2

lemma V.w (h : V e x) : V (extE e) (fun t => x t.1) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.castSucc,fun t => by simp [extE, hi]⟩

lemma lastV (e : X → Fin n → ℝ) : V (extE e) Prod.snd :=
  ⟨Fin.last n,fun t => by simp [extE]⟩

lemma D.congr (h : D L e P) (he : ∀ A t, P A t ↔ Q A t) : D L e Q := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun A t => (hp A t).trans (he A t)⟩

lemma D.neg (h : D L e P) : D L e (fun A t => ¬ P A t) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.neg p,fun A t => by simp only [Satisfies,hp]⟩

lemma D.and (h : D L e P) (k : D L e Q) : D L e (fun A t => P A t ∧ Q A t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨.and p q,fun A t => by simp only [Satisfies,hp,hq]⟩

lemma D.or (h : D L e P) (k : D L e Q) : D L e (fun A t => P A t ∨ Q A t) :=
  (h.neg.and k.neg).neg.congr fun _ _ => by tauto

lemma dex {R : Set ℝ → X → ℝ → Prop}
    (h : V (extE e) Prod.snd → D L (extE e) (fun A t => R A t.1 t.2)) :
    D L e (fun A t => ∃ z, R A t z) := by
  obtain ⟨p,hp⟩ := h (lastV e)
  exact ⟨.ex p,fun A t => by
    rw [Satisfies]
    exact exists_congr fun z => hp A (t,z)⟩

lemma V.lt (h : V e x) (k : V e y) : D L e (fun _ t => x t < y t) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨.lt (.var i) (.var j),fun _ _ => by simp [Satisfies,evalTerm,hi,hj]⟩

lemma V.mem (h : V e x) (p : RFormula L 1) :
    D L e (fun A t => x t ∈ definableSet p A) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨rf ⟨id,id,id⟩ (fun _ => i) p,fun A t => ?_⟩
  rw [erf]
  simp [Function.comp_def,hi,definableSet]

def unary (x : ℝ) : Fin 1 → ℝ := fun _ => x
lemma uv : V unary id := ⟨0,fun _ => rfl⟩

lemma formula {S : Set ℝ → Set ℝ} (h : D L unary (fun A x => x ∈ S A)) :
    ∃ p : RFormula L 1, ∀ A, definableSet p A = S A := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun A => Set.ext (hp A)⟩

lemma tailClub (a : O) (ha : a < omega1) : IsClub {b | b < omega1 ∧ a ≤ b} := by
  refine ⟨fun _ h => h.1,fun b hb => ?_,fun c hc hl h => ?_⟩
  · have hm := max_lt ha hb
    exact ⟨succ (max a b), ⟨(Cardinal.isSuccLimit_omega 1).succ_lt hm,
      (le_max_left _ _).trans (le_succ _)⟩, (le_max_right _ _).trans_lt (lt_succ _)⟩
  · obtain ⟨b,hb,_,hbc⟩ := h 0 (lt_of_le_of_ne (show (0 : O) ≤ _ from bot_le) (Ordinal.isSuccLimit_iff.mp hl).1.symm)
    exact ⟨hc,hb.2.trans hbc.le⟩

lemma meetClub {C E : Set O} (hC : IsClub C) (hE : IsClub E) :
    IsClub {a | a ∈ C ∧ a ∈ E ∧ IsSuccLimit a} := by
  refine ⟨fun a h => hC.1 a h.1,fun b hb => ?_, fun c hc hl h => ?_⟩
  · let T := {a : O // a < omega1}
    have step : ∀ i : T, ∃ j : T, i < j ∧ j.val ∈ E ∧
        ∃ k ∈ C, i.val < k ∧ k < j.val := by
      intro i
      obtain ⟨k,hk,hik⟩ := hC.2.1 _ i.2
      obtain ⟨j,hj,hkj⟩ := hE.2.1 _ (hC.1 _ hk)
      exact ⟨⟨j,hE.1 _ hj⟩,hik.trans hkj,hj,k,hk,hik,hkj⟩
    choose g hg using step
    let u : ℕ → T := Nat.rec ⟨b,hb⟩ (fun _ i => g i)
    let f : ℕ → O := fun n => (u n).val
    let a := ⨆ n, f n
    have hu (n : ℕ) : f n < f (n+1) := (hg (u n)).1
    have hfa (n : ℕ) : f n < a := (hu n).trans_le (Ordinal.le_iSup f (n+1))
    have ha : a < omega1 := Ordinal.iSup_lt_omega_one (fun n => (u n).2)
    have hl : IsSuccLimit a := by
      refine Ordinal.isSuccLimit_iff.mpr ⟨((show (0 : O) ≤ _ from bot_le).trans_lt (hfa 0)).ne',
        isSuccPrelimit_of_succ_lt fun d hd => ?_⟩
      obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hd
      exact (succ_le_of_lt hn).trans_lt (hfa n)
    refine ⟨a,⟨hC.2.2 a ha hl ?_,hE.2.2 a ha hl ?_,hl⟩,hfa 0⟩
    · intro d hd
      obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hd
      obtain ⟨k,hk,hik,hkj⟩ := (hg (u n)).2.2
      exact ⟨k,hk,hn.trans hik,hkj.trans (hfa (n+1))⟩
    · intro d hd
      obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hd
      exact ⟨f (n+1),(hg (u n)).2.1,hn.trans (hu n),hfa (n+1)⟩
  · refine ⟨hC.2.2 c hc hl ?_, hE.2.2 c hc hl ?_,hl⟩
    · intro b hb
      obtain ⟨a,ha,h'⟩ := h b hb
      exact ⟨a,ha.1,h'⟩
    · intro b hb
      obtain ⟨a,ha,h'⟩ := h b hb
      exact ⟨a,ha.2.1,h'⟩

lemma baseClub : IsClub {a : O | a < omega1 ∧ Ordinal.omega0 ≤ a} :=
  tailClub _ Ordinal.omega0_lt_omega_one

lemma minimum {A : Set ℝ} {a : O} (h : HasOrderType A a) (P : ℝ → Prop)
    (hp : ∃ x ∈ A, P x) : ∃ x ∈ A, P x ∧ ∀ y ∈ A, P y → x ≤ y := by
  obtain ⟨wo,_⟩ := h
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨z,hz,hm⟩ := wo.wf.has_min {y : A | P y.val} ⟨⟨x,hx⟩,hp⟩
  exact ⟨z,z.2,hz,fun y hy py => le_of_not_gt (hm ⟨y,hy⟩ py)⟩

def U : RFormula .ord 1 := .predU (.var 0)
lemma Ueq (A : Set ℝ) : definableSet U A = A := by
  ext x
  simp [U,definableSet,Satisfies,evalTerm]

lemma identity : IsOrdinator .ord id := by
  refine ⟨U,_,baseClub,fun a _ A hA => ?_⟩
  rw [Ueq]
  exact hA

lemma finiteType {A : Set ℝ} {a : O} (hA : HasOrderType A a) (h : A.Finite) :
    a = (A.ncard : O) := by
  obtain ⟨wo,rfl⟩ := hA
  let := h.fintype
  rw [Ordinal.type_fintype, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

lemma initial (n : ℕ) : ∃ p : RFormula .ord 1, ∀ (A : Set ℝ) (a : O),
    HasOrderType A a → A.Infinite →
    (definableSet p A).Finite ∧ (definableSet p A).ncard = n := by
  induction n with
  | zero =>
    refine ⟨.lt (.var 0) (.var 0),fun A _ _ _ => ?_⟩
    simp [definableSet,Satisfies,evalTerm]
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    let B (A : Set ℝ) := definableSet p A
    let S (A : Set ℝ) := {x | x ∈ B A ∨ (x ∈ definableSet U A ∧ x ∉ B A) ∧
        ¬ ∃ y, (y ∈ definableSet U A ∧ y ∉ B A) ∧ y < x}
    obtain ⟨q,hq⟩ : ∃ q : RFormula .ord 1, ∀ A, definableSet q A = S A := by
      apply formula
      refine (uv.mem p).or (((uv.mem U).and (uv.mem p).neg).and (D.neg ?_))
      apply dex
      intro y
      exact ((y.mem U).and (y.mem p).neg).and (y.lt uv.w)
    refine ⟨q,fun A a hA hi => ?_⟩
    obtain ⟨hf,hc⟩ := hp A a hA hi
    have hex : ∃ x ∈ A, x ∉ B A := by
      by_contra! h
      exact hi (hf.subset fun x hx => h x hx)
    obtain ⟨x,hx,hb,hm⟩ := minimum hA _ hex
    have hs : S A = insert x (B A) := by
      ext z
      simp only [S, Ueq, mem_ofPred_eq, mem_insert_iff]
      constructor
      · rintro (hz|⟨⟨hz,hb'⟩,hn⟩)
        · exact Or.inr hz
        · exact Or.inl (le_antisymm (le_of_not_gt fun h => hn ⟨x,⟨hx,hb⟩,h⟩) (hm z hz hb'))
      · rintro (rfl|hz)
        · exact Or.inr ⟨⟨hx,hb⟩,fun ⟨y,hy,h'⟩ => (hm y hy.1 hy.2).not_gt h'⟩
        · exact Or.inl hz
    rw [hq,hs,ncard_insert_of_notMem hb hf]
    exact ⟨hf.insert x,congrArg Nat.succ hc⟩

lemma constant (n : ℕ) : IsOrdinator .ord (fun _ => (n : O)) := by
  obtain ⟨p,hp⟩ := initial n
  refine ⟨p,_,baseClub,fun a ha A hA => ?_⟩
  have hi : A.Infinite := fun h =>
    (Ordinal.natCast_lt_omega0 A.ncard).not_ge ((finiteType hA h) ▸ ha.2)
  obtain ⟨hf,hc⟩ := hp A a hA hi
  let := hf.fintype
  refine ⟨inferInstanceAs (IsWellOrder (definableSet p A) (· < ·)),?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc
  rw [Ordinal.type_fintype,hc]

lemma rangeType {Y : Type} [LinearOrder Y] [WellFoundedLT Y] (f : Y → ℝ)
    (hf : StrictMono f) : HasOrderType (range f) (Ordinal.type ((· < ·) : Y → Y → Prop)) := by
  let i := hf.orderIso
  let : WellFoundedLT (range f) := ⟨InvImage.wf i.symm wellFounded_lt |>.mono
    (fun _ _ h => i.symm.strictMono h)⟩
  refine ⟨inferInstanceAs (IsWellOrder (range f) (· < ·)), ?_⟩
  change Ordinal.type ((· < ·) : range f → range f → Prop) = _
  exact le_antisymm (Ordinal.type_le_iff'.mpr ⟨⟨i.symm.toEquiv.toEmbedding, i.symm.lt_iff_lt⟩⟩)
    (Ordinal.type_le_iff'.mpr ⟨⟨i.toEquiv.toEmbedding, i.lt_iff_lt⟩⟩)

lemma unboundedCopy (a : O) (ha : a < omega1) (hl : IsSuccLimit a) :
    ∃ A, HasOrderType A a ∧ ∀ x : ℝ, ∃ t ∈ A, x < t := by
  let : Countable a.ToType := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_toType]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp ha)
  let : NoMaxOrder a.ToType := by
    apply Ordinal.isSuccPrelimit_type_lt_iff.mp
    rw [Ordinal.type_toType]
    exact (Ordinal.isSuccLimit_iff.mp hl).2
  let : Nonempty a.ToType := by
    by_contra! h
    exact (Ordinal.isSuccLimit_iff.mp hl).1 (by rw [← Ordinal.type_toType a, Ordinal.type_eq_zero_iff_isEmpty]; assumption)
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense a.ToType ℝ
  have mk (g : a.ToType → ℝ) (hg : StrictMono g) : HasOrderType (range g) a := by
    simpa only [Ordinal.type_toType] using rangeType g hg
  by_cases h : BddAbove (range f)
  · let m := sSup (range f)
    have lt (i : a.ToType) : f i < m := by
      obtain ⟨j,hj⟩ := exists_gt i
      exact (f.strictMono hj).trans_le (le_csSup h (mem_range_self j))
    let g (i : a.ToType) := 1 / (m - f i)
    refine ⟨range g,mk g (fun i j hij => one_div_lt_one_div_of_lt
      (sub_pos.mpr (lt j)) (sub_lt_sub_left (f.strictMono hij) _)),fun x => ?_⟩
    obtain ⟨r,hxr,hr⟩ := exists_gt (max x 0) |>.imp fun r h => max_lt_iff.mp h
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (show m - 1/r < sSup (range f) from sub_lt_self _ (by positivity))
    refine ⟨g i,mem_range_self i,hxr.trans ?_⟩
    exact (lt_div_iff₀ (sub_pos.mpr (lt i))).mpr (by
      rw [mul_comm]; exact (lt_div_iff₀ hr).mp (by linarith))
  · exact ⟨_,mk f f.strictMono,not_bddAbove_iff.mp h⟩

lemma gapMap (x z : ℝ) (hxz : x < z) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Function.Surjective f ∧
      (∀ t, t ≤ x ∨ z ≤ t → f t = t) ∧ ∀ t, x < t → t < z → f t < t := by
  let d (t : ℝ) := max 0 (min (t-x) (z-t))
  let f (t : ℝ) := t - d t / 2
  have fix (t : ℝ) (ht : t ≤ x ∨ z ≤ t) : f t = t := by
    have hd : min (t-x) (z-t) ≤ 0 := by
      rcases ht with ht|ht
      · exact (min_le_left _ _).trans (sub_nonpos.mpr ht)
      · exact (min_le_right _ _).trans (sub_nonpos.mpr ht)
    simp [f,d,max_eq_left hd]
  refine ⟨f,?_,?_,fix,?_⟩
  · intro a b hab
    have hd : d b ≤ d a + (b-a) := by
      unfold d
      apply max_le
      · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr hab.le)
      · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
        rw [← min_add_add_right]
        exact le_min (by linarith [min_le_left (b-x) (z-b)])
          (by linarith [min_le_right (b-x) (z-b)])
    unfold f
    linarith
  · intro t
    by_cases h : t ≤ x ∨ z ≤ t
    · exact ⟨t,fix _ h⟩
    push Not at h
    have hc : Continuous f := by unfold f d; fun_prop
    have ht : t ∈ Icc (f x) (f z) := by
      rw [fix x (Or.inl le_rfl),fix z (Or.inr le_rfl)]
      exact ⟨h.1.le,h.2.le⟩
    obtain ⟨a,_,ha⟩ := intermediate_value_Icc hxz.le hc.continuousOn ht
    exact ⟨a,ha⟩
  · intro t ht hz
    have hd : 0 < d t := lt_max_of_lt_right (lt_min (sub_pos.mpr ht) (sub_pos.mpr hz))
    exact sub_lt_self _ (half_pos hd)

lemma moveTerm (f : ℝ → ℝ) (p : RTerm .ord n) (e : Fin n → ℝ) :
    evalTerm p (f ∘ e) = f (evalTerm p e) := by
  cases p with
  | var i => simp [evalTerm]
  | add h | mul h | exp h => contradiction

lemma moveFormula {A : Set ℝ} (f : ℝ → ℝ) (hm : StrictMono f)
    (hs : Function.Surjective f) (hf : ∀ t ∈ A, f t = t)
    (p : RFormula .ord n) (e : Fin n → ℝ) :
    Satisfies A p (f ∘ e) ↔ Satisfies A p e := by
  induction p with
  | eq x y => simp only [Satisfies, moveTerm, hm.injective.eq_iff]
  | lt x y => simp only [Satisfies, moveTerm, hm.lt_iff_lt]
  | predU t =>
    rw [Satisfies,Satisfies,moveTerm]
    exact ⟨fun h => by have he := hm.injective (hf _ h); rwa [he] at h,fun h => by rwa [hf _ h]⟩
  | neg p ih => simp only [Satisfies, ih]
  | and p q ih jh => simp only [Satisfies, ih,jh]
  | ex p ih =>
    simp only [Satisfies]
    have he (x : ℝ) : Fin.snoc (f ∘ e) (f x) = f ∘ Fin.snoc e x := by
      funext i
      cases i using Fin.lastCases <;> simp
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hs y
      rw [he,ih] at hy
      exact ⟨x,hy⟩
    · rintro ⟨x,hx⟩
      exact ⟨f x,by rwa [he,ih]⟩

lemma between {A : Set ℝ} {a b : O} (hA : HasOrderType A a)
    (hu : ∀ x : ℝ, ∃ t ∈ A, x < t) (p : RFormula .ord 1)
    (hp : HasOrderType (definableSet p A) b) {x y : ℝ} (hy : y ∈ definableSet p A)
    (hxy : x < y) : ∃ t ∈ A, x < t ∧ t ≤ y := by
  obtain ⟨z,hz,hyz,hmin⟩ := minimum hA (fun t => y < t) (hu y)
  by_contra hn
  obtain ⟨f,hm,hs,hfix,hd⟩ := gapMap x z (hxy.trans hyz)
  have hf : ∀ t ∈ A, f t = t := by
    intro t ht
    apply hfix
    by_cases h : t ≤ x
    · exact Or.inl h
    exact Or.inr (hmin t ht (lt_of_not_ge fun h' => hn ⟨t,ht,lt_of_not_ge h,h'⟩))
  obtain ⟨w,hw,hw',hwmin⟩ := minimum hp (fun t => f t < t) ⟨y,hy,hd y hxy hyz⟩
  have hwf : f w ∈ definableSet p A :=
    (moveFormula f hm hs hf p (fun _ => w)).mpr hw
  exact (hwmin _ hwf (hm hw')).not_gt hw'

lemma bound (F : Func) (h : IsOrdinator .ord F) :
    ∃ C, IsClub C ∧ ∀ a ∈ C, F a ≤ a := by
  obtain ⟨p,C,hC,hp⟩ := h
  refine ⟨_,meetClub hC hC,fun a ha => ?_⟩
  obtain ⟨A,hA,hu⟩ := unboundedCopy a (hC.1 _ ha.1) ha.2.2
  have hB := hp a ha.1 A hA
  choose g hg using fun x : ℝ => minimum hA (fun t => x < t) (hu x)
  let f : definableSet p A → A := fun x => ⟨g x,(hg x).1⟩
  have hf : StrictMono f := by
    intro x y hxy
    obtain ⟨t,ht,xt,ty⟩ := between hA hu p hB y.2 hxy
    exact (((hg x).2.2 t ht xt).trans ty).trans_lt (hg y).2.1
  obtain ⟨wa,ea⟩ := hA
  obtain ⟨wb,eb⟩ := hB
  rw [← eb,← ea]
  exact Ordinal.type_le_iff'.mpr ⟨⟨⟨f,hf.injective⟩,hf.lt_iff_lt⟩⟩

def pos (l r z : ℝ) := 1/(r-z) - 1/(z-l)
lemma posMono (l r : ℝ) : StrictMonoOn (pos l r) (Ioo l r) := by
  intro u hu v hv h
  exact sub_lt_sub (one_div_lt_one_div_of_lt (sub_pos.mpr hv.2) (sub_lt_sub_left h _))
    (one_div_lt_one_div_of_lt (sub_pos.mpr hu.1) (sub_lt_sub_right h _))

def code (l r x : ℝ) := {z | z ∈ Ioo l r ∧ pos l r z = x}
lemma poly {l r z x : ℝ} (h : z ∈ Ioo l r) :
    pos l r z = x ↔ x*z*r + x*l*z + l + r = x*l*r + x*z*z + z + z := by
  have a := sub_pos.mpr h.1
  have b := sub_pos.mpr h.2
  unfold pos
  field_simp
  constructor <;> intro H <;> linarith

lemma placeExists (l r x : ℝ) (h : l < r) : (code l r x).Nonempty := by
  let f (z : ℝ) := z-l-(r-z)-x*(z-l)*(r-z)
  have a : f l < 0 := by unfold f; simp; linarith
  have b : 0 < f r := by unfold f; simp; linarith
  obtain ⟨z,⟨hz,hr⟩,he⟩ := intermediate_value_Icc h.le
    (show ContinuousOn f (Icc l r) by unfold f; fun_prop) (show (0:ℝ) ∈ Icc (f l) (f r) from ⟨a.le,b.le⟩)
  have hz' : z ∈ Ioo l r := ⟨hz.lt_of_ne (by rintro rfl; exact a.ne he),
    hr.lt_of_ne (by rintro rfl; exact b.ne' he)⟩
  refine ⟨z,hz',(poly hz').mpr ?_⟩
  unfold f at he
  linarith

def place (l r x : ℝ) := if h : l < r then (placeExists l r x h).choose else 0
lemma placed {l r : ℝ} (h : l < r) (x : ℝ) : place l r x ∈ code l r x := by
  rw [place,dif_pos h]
  exact (placeExists l r x h).choose_spec
lemma unique {l r x z : ℝ} (h : z ∈ code l r x) : place l r x = z :=
  (posMono l r).injOn (placed (h.1.1.trans h.1.2) x).1 h.1
    ((placed (h.1.1.trans h.1.2) x).2.trans h.2.symm)
lemma placeMono {l r : ℝ} (h : l < r) : StrictMono (place l r) := by
  intro x y hxy
  exact ((posMono l r).lt_iff_lt (placed h x).1 (placed h y).1).mp
    (by rwa [(placed h x).2,(placed h y).2])

def plusS (A B : Set ℝ) := {z | (∃ x ∈ A, z ∈ code 0 1 x) ∨ ∃ y ∈ B, z ∈ code 1 2 y}
def edge (B : Set ℝ) (l r : ℝ) :=
  (r ∈ B ∧ l < r ∧ ¬ ∃ t, t ∈ B ∧ l < t ∧ t < r) ∨
  (r = l + 1 ∧ ¬ ∃ t, t ∈ B ∧ l < t)
def timesS (A B : Set ℝ) := {z | ∃ l ∈ B, ∃ r, edge B l r ∧ ∃ x ∈ A, z ∈ code l r x}

class Rich (L : RealLang) : Prop where
  a : L.hasAdd = true
  m : L.hasMul = true

def T (L : RealLang) (e : X → Fin n → ℝ) (x : X → ℝ) :=
  ∃ p : RTerm L n, ∀ t, evalTerm p (e t) = x t
lemma V.term (h : V e x) : T L e x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨.var i,by simp [evalTerm,hi]⟩
lemma T.eq (h : T L e x) (k : T L e y) : D L e (fun _ t => x t = y t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨.eq p q,by simp [Satisfies,hp,hq]⟩
lemma T.exp (h : T .exp e x) : T .exp e (fun t => Real.exp (x t)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.exp rfl p,by simp [evalTerm,hp]⟩

variable [Rich L]
lemma T.a (h : T L e x) (k : T L e y) : T L e (fun t => x t + y t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨.add Rich.a p q,by simp [evalTerm,hp,hq]⟩
lemma T.mul (h : T L e x) (k : T L e y) : T L e (fun t => x t * y t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨.mul Rich.m p q,by simp [evalTerm,hp,hq]⟩

lemma zeroD (h : V e x) : D L e (fun _ t => x t = 0) :=
  ((h.term.a h.term).eq h.term).congr fun _ _ => by simp
lemma oneD (h : V e x) : D L e (fun _ t => x t = 1) :=
  (((h.term.mul h.term).eq h.term).and (zeroD h).neg).congr fun _ _ => by
    constructor
    · rintro ⟨h1,h2⟩
      exact mul_left_cancel₀ h2 (by rwa [mul_one])
    · intro he
      simp [he]

variable {l r z : X → ℝ}
lemma codeD (hl : V e l) (hr : V e r) (hz : V e z) (hx : V e x) :
    D L e (fun _ t => z t ∈ code (l t) (r t) (x t)) := by
  have i : T L e l := hl.term
  have j : T L e r := hr.term
  have k : T L e z := hz.term
  have u : T L e x := hx.term
  refine (((hl.lt hz).and (hz.lt hr)).and
    ((((((u.mul k).mul j).a ((u.mul i).mul k)).a i).a j).eq
      (((((u.mul i).mul j).a ((u.mul k).mul k)).a k).a k))).congr ?_
  intro A t
  exact and_congr_right fun h => (poly h).symm

lemma edgeD (p : RFormula L 1) (hl : V e l) (hr : V e r) :
    D L e (fun A t => edge (definableSet p A) (l t) (r t)) := by
  have addOne : D L e (fun _ t => r t = l t + 1) := by
    suffices D L e (fun _ t => ∃ u : ℝ, u = 1 ∧ r t = l t + u) from
      this.congr fun _ _ => by simp
    apply dex
    intro u
    exact (oneD u).and (hr.w.term.eq (hl.w.term.a u.term))
  refine ((hr.mem p).and ((hl.lt hr).and (D.neg ?_))).or (addOne.and (D.neg ?_))
  · apply dex
    intro t
    exact (t.mem p).and ((hl.w.lt t).and (t.lt hr.w))
  · apply dex
    intro t
    exact (t.mem p).and (hl.w.lt t)

lemma timesD (p q : RFormula L 1) :
    D L unary (fun A z => z ∈ timesS (definableSet p A) (definableSet q A)) := by
  apply dex
  intro l
  refine (l.mem q).and ?_
  apply dex
  intro r
  refine (edgeD q l.w r).and ?_
  apply dex
  intro x
  exact (x.mem p).and (codeD l.w.w r.w uv.w.w.w x)

lemma plusD (p q : RFormula L 1) :
    D L unary (fun A z => z ∈ plusS (definableSet p A) (definableSet q A)) := by
  suffices D L unary (fun A z => ∃ l : ℝ, l = 0 ∧ ∃ r : ℝ, r = 1 ∧
      ∃ s : ℝ, s = r+r ∧ ((∃ x ∈ definableSet p A, z ∈ code l r x) ∨
      ∃ y ∈ definableSet q A, z ∈ code r s y)) from
    this.congr fun _ _ => by norm_num [plusS]
  apply dex
  intro l
  refine (zeroD l).and ?_
  apply dex
  intro r
  refine (oneD r).and ?_
  apply dex
  intro s
  refine (s.term.eq (r.w.term.a r.w.term)).and (D.or ?_ ?_)
  · apply dex
    intro x
    exact (x.mem p).and (codeD l.w.w.w r.w.w uv.w.w.w.w x)
  · apply dex
    intro y
    exact (y.mem q).and (codeD r.w.w s.w uv.w.w.w.w y)

lemma logistic : ∃ ψ : RFormula .exp 2,
    ∀ x y : ℝ, Satisfies ∅ ψ (env2 x y) ↔ y = (1 + Real.exp (-x))⁻¹ := by
  let : Rich .exp := ⟨rfl,rfl⟩
  let E (t : ℝ × ℝ) := env2 t.1 t.2
  have hx : V E Prod.fst := ⟨0,fun _ => rfl⟩
  have hy : V E Prod.snd := ⟨1,fun _ => rfl⟩
  have H : D .exp E (fun _ t => ∃ a : ℝ, a = 0 ∧ ∃ b : ℝ, b = 1 ∧
      ∃ w : ℝ, t.1 + w = a ∧ t.2 * (b + Real.exp w) = b) := by
    apply dex
    intro a
    refine (zeroD a).and ?_
    apply dex
    intro b
    refine (oneD b).and ?_
    apply dex
    intro w
    exact ((hx.w.w.w.term.a w.term).eq a.w.w.term).and
      ((hy.w.w.w.term.mul (b.w.term.a w.term.exp)).eq b.w.term)
  obtain ⟨p,hp⟩ := H
  refine ⟨p,fun x y => (hp ∅ (x,y)).trans ?_⟩
  simp only [exists_eq_left]
  constructor
  · rintro ⟨w,hw,he⟩
    rw [show w = -x by linarith] at he
    exact eq_inv_of_mul_eq_one_left he
  · intro he
    exact ⟨-x,by ring,by rw [he,inv_mul_cancel₀ (by positivity)]⟩

variable {A B : Set ℝ} {a b : O}
lemma plusType (ha : HasOrderType A a) (hb : HasOrderType B b) :
    HasOrderType (plusS A B) (a+b) := by
  obtain ⟨wa,rfl⟩ := ha
  obtain ⟨wb,rfl⟩ := hb
  let : WellFoundedLT A := ⟨wa.wf⟩
  let : WellFoundedLT B := ⟨wb.wf⟩
  let f : A ⊕ₗ B → ℝ := fun s => Sum.elim (fun x : A => place 0 1 x)
    (fun y : B => place 1 2 y) (ofLex s)
  have h : (1:ℝ) < 2 := by norm_num
  have hf : StrictMono f := by
    intro x y hxy
    cases hxy with
    | @inl i j hij => exact placeMono zero_lt_one (show i.val < j.val from hij)
    | @inr i j hij => exact placeMono h (show i.val < j.val from hij)
    | sep i j => exact (placed zero_lt_one i.val).1.2.trans (placed h j.val).1.1
  have he : plusS A B = range f := by
    ext z
    constructor
    · rintro (⟨x,hx,hz⟩|⟨x,hx,hz⟩)
      · exact ⟨toLex (.inl ⟨x,hx⟩),unique hz⟩
      · exact ⟨toLex (.inr ⟨x,hx⟩),unique hz⟩
    · rintro ⟨s,rfl⟩
      induction s using Lex.rec with
      | h s =>
        cases s with
        | inl x => exact Or.inl ⟨x,x.2,placed zero_lt_one x⟩
        | inr x => exact Or.inr ⟨x,x.2,placed h x⟩
  let : WellFoundedLT (A ⊕ₗ B) := ⟨(inferInstance : (IsWellOrder (A ⊕ B) (Sum.Lex ((· < ·) : A → A → Prop) ((· < ·) : B → B → Prop)))).wf⟩
  rw [he,← Ordinal.type_sum_lex]
  exact rangeType f hf

lemma edges (hb : HasOrderType B b) (l : ℝ) :
    ∃ r, l < r ∧ (∀ t ∈ B, l < t → r ≤ t) ∧ ∀ s, edge B l s ↔ s = r := by
  by_cases h : ∃ t ∈ B, l < t
  · obtain ⟨r,hr,hl,hm⟩ := minimum hb _ h
    refine ⟨r,hl,hm,fun s => ⟨?_,?_⟩⟩
    · rintro (⟨hs,ls,hn⟩|⟨_,hn⟩)
      · exact le_antisymm (le_of_not_gt fun h' => hn ⟨r,hr,hl,h'⟩) (hm s hs ls)
      · exact (hn h).elim
    · rintro rfl
      exact Or.inl ⟨hr,hl,fun ⟨t,ht,lt',tr⟩ => (hm t ht lt').not_gt tr⟩
  · exact ⟨l+1,by linarith,fun t ht lt' => (h ⟨t,ht,lt'⟩).elim,fun s =>
      ⟨by rintro (⟨hs,ls,_⟩|⟨hs,_⟩); exact (h ⟨s,hs,ls⟩).elim; exact hs,
       fun hs => Or.inr ⟨hs,h⟩⟩⟩

lemma timesType (ha : HasOrderType A a) (hb : HasOrderType B b) :
    HasOrderType (timesS A B) (a*b) := by
  choose r hr using edges hb
  obtain ⟨wa,rfl⟩ := ha
  obtain ⟨wb,rfl⟩ := hb
  let : WellFoundedLT A := ⟨wa.wf⟩
  let : WellFoundedLT B := ⟨wb.wf⟩
  let f : B ×ₗ A → ℝ := fun s => place (ofLex s).1 (r (ofLex s).1) (ofLex s).2
  have hf : StrictMono f := by
    intro x y hxy
    cases hxy with
    | left i j h => exact ((placed (hr _).1 i.val).1.2.trans_le
        ((hr _).2.1 _ (Subtype.property _) h)).trans (placed (hr _).1 j.val).1.1
    | right i h => exact placeMono (hr _).1 h
  have he : timesS A B = range f := by
    ext z
    constructor
    · rintro ⟨l,hl,s,hs,x,hx,hz⟩
      rw [(hr l).2.2 s |>.mp hs] at hz
      exact ⟨toLex (⟨l,hl⟩,⟨x,hx⟩),unique hz⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,(ofLex s).1.2,_,((hr _).2.2 _).mpr rfl,_,(ofLex s).2.2,placed (hr _).1 _⟩
  rw [he,← Ordinal.type_prod_lex]
  exact rangeType f hf

lemma closed (L : RealLang) [Rich L] (F G : Func)
    (hF : IsOrdinator L F) (hG : IsOrdinator L G) :
    IsOrdinator L (fun a => F a + G a) ∧ IsOrdinator L (fun a => F a * G a) := by
  obtain ⟨p,C,hC,hp⟩ := hF
  obtain ⟨q,E,hE,hq⟩ := hG
  obtain ⟨s,hs⟩ := formula (S := fun A => plusS (definableSet p A) (definableSet q A)) (plusD p q)
  obtain ⟨t,ht⟩ := formula (S := fun A => timesS (definableSet p A) (definableSet q A)) (timesD p q)
  refine ⟨⟨s,_,meetClub hC hE,fun a ha A hA => ?_⟩,⟨t,_,meetClub hC hE,fun a ha A hA => ?_⟩⟩
  · rw [hs]
    exact plusType (hp a ha.1 A hA) (hq a ha.2.1 A hA)
  · rw [ht]
    exact timesType (hp a ha.1 A hA) (hq a ha.2.1 A hA)

lemma powers (n : ℕ) : IsOrdinator .ring (fun a => a ^ n) := by
  let : Rich .ring := ⟨rfl,rfl⟩
  induction n with
  | zero => simpa using promote ar (promote oa (constant 1))
  | succ n ih =>
    simp only [pow_succ]
    exact (closed .ring _ _ ih (promote ar (promote oa identity))).2

lemma exclude (F : Func) (hf : ∀ a, 1 < a → a < F a) : ¬ IsOrdinator .ord F := by
  intro h
  obtain ⟨C,hC,hf'⟩ := bound F h
  obtain ⟨a,ha,ha'⟩ := hC.2.1 1 (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
  exact (hf a ha').not_ge (hf' a ha)

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_453352.main := by
  let : Rich .ring := ⟨rfl,rfl⟩
  let : Rich .exp := ⟨rfl,rfl⟩
  refine ⟨fun _ => ⟨promote oa,promote ar,promote re⟩,
    ⟨identity,constant,closed .ring,fun n _ => ⟨powers n,promote re (powers n)⟩⟩,
    ⟨bound,exclude _ ?_,exclude _ ?_⟩,logistic,closed .exp⟩
  · intro a ha
    rw [pow_two]
    simpa using mul_lt_mul_of_pos_left ha (zero_lt_one.trans ha)
  · intro a _
    exact lt_succ a
