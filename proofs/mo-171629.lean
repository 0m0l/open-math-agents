import OMAStatements.S_mo_171629
import Mathlib.Tactic
open OMA.S_mo_171629
namespace OMA.P_mo_171629
variable {I : DirectedPoset} {S : FrameDirSys I}
variable {L M : Frame}

lemma mono (f : FrameHom L M) {a b} (h : L.le a b) : M.le (f.toFun a) (f.toFun b) := by
  have e : L.inf a b = a := L.le_antisymm (L.inf_le_left ..) (L.le_inf (L.le_refl _) h)
  rw [← e, f.map_inf] at ⊢
  exact M.inf_le_right .. 

lemma botjoin (L : Frame) : L.sSup (fun x : Empty => nomatch x) = L.bot :=
  L.le_antisymm (L.sSup_le _ _ (fun x => nomatch x)) (L.bot_le _)

lemma mapbot (f : FrameHom L M) : f.toFun L.bot = M.bot := by
  rw [← botjoin L, f.map_sSup]
  apply M.le_antisymm _ (M.bot_le _)
  exact M.sSup_le _ _ (fun x => nomatch x)

lemma infcomm (L : Frame) (a b : L.Carrier) : L.inf a b = L.inf b a :=
  L.le_antisymm (L.le_inf (L.inf_le_right ..) (L.inf_le_left ..))
    (L.le_inf (L.inf_le_right ..) (L.inf_le_left ..))

def sub (U V : CIdeal S) : Prop := ∀ i a, U.mem i a → V.mem i a
lemma ext {U V : CIdeal S} (h : sub U V) (h' : sub V U) : U = V := by
  cases U with
  | mk u hu hc hj =>
    cases V with
    | mk v hv vc vj =>
      have : u = v := funext fun i => funext fun a => propext ⟨h i a, h' i a⟩
      subst v
      rfl

def gen (P : ∀ i, (S.frm i).Carrier → Prop) : CIdeal S where
  mem i a := ∀ U : CIdeal S, (∀ j b, P j b → U.mem j b) → U.mem i a
  down h ha U hU := U.down h (ha U hU)
  compat h a := ⟨fun ha U hU => (U.compat h a).mp (ha U hU),
    fun ha U hU => (U.compat h a).mpr (ha U hU)⟩
  join_closed i {α} f h U hU := U.join_closed i f (fun x => h x U hU)

def principal (i : I.Idx) (a : (S.frm i).Carrier) : CIdeal S where
  mem j b := ∀ U : CIdeal S, U.mem i a → U.mem j b
  down h hb U hU := U.down h (hb U hU)
  compat h b := ⟨fun hb U hU => (U.compat h b).mp (hb U hU),
    fun hb U hU => (U.compat h b).mpr (hb U hU)⟩
  join_closed j {α} f hf U hU := U.join_closed j f (fun x => hf x U hU)

lemma pself (i : I.Idx) (a : (S.frm i).Carrier) : (principal (S := S) i a).mem i a :=
  fun _ h => h
lemma pSub {i : I.Idx} {a : (S.frm i).Carrier} {U : CIdeal S} :
    sub (principal i a) U ↔ U.mem i a :=
  ⟨fun h => h i a (pself i a), fun h _ _ h' => h' U h⟩

def meet (U V : CIdeal S) : CIdeal S where
  mem i a := U.mem i a ∧ V.mem i a
  down h ha := ⟨U.down h ha.1, V.down h ha.2⟩
  compat h a := and_congr (U.compat h a) (V.compat h a)
  join_closed i {α} f hf := ⟨U.join_closed i f (fun x => (hf x).1),
    V.join_closed i f (fun x => (hf x).2)⟩

def join {α : Type} (f : α → CIdeal S) : CIdeal S :=
  gen (fun i a => ∃ x, (f x).mem i a)
lemma lejoin {α : Type} (f : α → CIdeal S) (x : α) : sub (f x) (join f) :=
  fun i a h U hU => hU i a ⟨x,h⟩
lemma joinle {α : Type} (f : α → CIdeal S) (V : CIdeal S)
    (h : ∀ x, sub (f x) V) : sub (join f) V :=
  fun i a ha => ha V (fun j b ⟨x,hx⟩ => h x j b hx)

def test (V : CIdeal S) (i : I.Idx) (a : (S.frm i).Carrier) : CIdeal S where
  mem j b := ∀ k (hi : I.le i k) (hj : I.le j k),
    V.mem k ((S.frm k).inf ((S.trans hi).toFun a) ((S.trans hj).toFun b))
  down hab hb k hi hj := V.down ((S.frm k).le_inf
    ((S.frm k).inf_le_left ..) ((S.frm k).le_trans ((S.frm k).inf_le_right ..) (mono (S.trans hj) hab))) (hb k hi hj)
  compat {j l} h b := by
    constructor
    · intro hb k hi hj
      obtain ⟨m, hkm, hlm⟩ := I.directed k l
      apply (V.compat hkm _).mp
      rw [(S.trans hkm).map_inf, S.trans_comp, S.trans_comp]
      have hh := hb m (I.le_trans hi hkm) hlm
      rw [S.trans_comp] at hh
      exact hh
    · intro hb k hi hl
      rw [S.trans_comp]
      exact hb k hi (I.le_trans h hl)
  join_closed j {α} f hf k hi hj := by
    rw [(S.trans hj).map_sSup]
    apply V.down ((S.frm k).inf_sSup _ _)
    exact V.join_closed k _ (fun x => hf x k hi hj)

lemma testSym (V : CIdeal S) (i j : I.Idx) (a : (S.frm i).Carrier) (b : (S.frm j).Carrier)
    (h : (test V i a).mem j b) : (test V j b).mem i a := by
  intro k hj hi
  rw [infcomm]
  exact h k hi hj

lemma join_dist {α : Type} (U : CIdeal S) (f : α → CIdeal S) :
    sub (meet U (join f)) (join (fun x => meet U (f x))) := by
  intro i a ha
  let V := join (fun x => meet U (f x))
  have ht : ∀ x, sub (f x) (test V i a) := by
    intro x j b hb k hi hj
    apply lejoin (fun x => meet U (f x)) x k
    exact ⟨U.down ((S.frm k).inf_le_left ..) ((U.compat hi a).mpr ha.1),
      (f x).down ((S.frm k).inf_le_right ..) (((f x).compat hj b).mpr hb)⟩
  have h := joinle f _ ht i a ha.2 i (I.le_refl i) (I.le_refl i)
  simp only [S.trans_refl] at h
  exact V.down ((S.frm i).le_inf ((S.frm i).le_refl _) ((S.frm i).le_refl _)) h

def idealFrame (S : FrameDirSys I) : Frame where
  Carrier := CIdeal S
  le := sub
  le_refl _ _ _ h := h
  le_trans h h' i a ha := h' i a (h i a ha)
  le_antisymm := ext
  top := gen (fun _ _ => True)
  le_top _ i a _ U hU := hU i a trivial
  bot := gen (fun _ _ => False)
  bot_le _ i a h := h _ (fun _ _ h => h.elim)
  inf := meet
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf h h' i a ha := ⟨h i a ha, h' i a ha⟩
  sSup := join
  le_sSup := lejoin
  sSup_le := joinle
  inf_sSup := join_dist

lemma ptop' (i : I.Idx) (U : CIdeal S) (h : U.mem i (S.frm i).top) : ∀ j b, U.mem j b := by
  intro j b
  obtain ⟨k, hi, hj⟩ := I.directed i j
  have ht := (U.compat hi _).mpr h
  rw [(S.trans hi).map_top] at ht
  exact (U.compat hj _).mp (U.down ((S.frm k).le_top _) ht)

def legs (i : I.Idx) : FrameHom (S.frm i) (idealFrame S) where
  toFun := principal i
  map_top := by
    apply ext ((idealFrame S).le_top _)
    intro j b _ U hU
    exact ptop' i U hU j b
  map_inf a b := by
    apply ext
    · intro j c hc
      exact ⟨pSub.mpr ((principal i a).down ((S.frm i).inf_le_left ..) (pself i a)) j c hc,
        pSub.mpr ((principal i b).down ((S.frm i).inf_le_right ..) (pself i b)) j c hc⟩
    · intro j c hc
      let V := principal (S := S) i ((S.frm i).inf a b)
      have ht : (test V i a).mem i b := by
        intro k hi hj
        rw [← (S.trans hi).map_inf]
        exact (V.compat hi _).mpr (pself i _)
      have h1 := pSub.mpr ht j c hc.2
      have h2 := pSub.mpr (testSym V i j a c h1) j c hc.1
      have h3 := h2 j (I.le_refl j) (I.le_refl j)
      simp only [S.trans_refl] at h3
      exact V.down ((S.frm j).le_inf ((S.frm j).le_refl _) ((S.frm j).le_refl _)) h3
  map_sSup f := by
    apply ext
    · apply pSub.mpr
      apply (join (fun x => principal i (f x))).join_closed
      intro x
      exact lejoin (fun x => principal i (f x)) x i _ (pself i _)
    · apply joinle
      intro x
      apply pSub.mpr
      exact (principal i ((S.frm i).sSup f)).down ((S.frm i).le_sSup f x) (pself i _)

def cone : FrameCocone S (idealFrame S) where
  leg := legs
  comm h a := by
    apply ext <;> apply pSub.mpr
    · exact ((principal _ a).compat h a).mpr (pself _ a)
    · exact ((principal _ ((S.trans h).toFun a)).compat h a).mp (pself _ _)

def pts (U : CIdeal S) := { p : Σ i, (S.frm i).Carrier // U.mem p.1 p.2 }
def val (ψ : FrameCocone S M) (U : CIdeal S) : M.Carrier :=
  M.sSup (fun p : pts U => (ψ.leg p.1.1).toFun p.1.2)

def pre (ψ : FrameCocone S M) (b : M.Carrier) : CIdeal S where
  mem i a := M.le ((ψ.leg i).toFun a) b
  down h ha := M.le_trans (mono _ h) ha
  compat h a := by rw [ψ.comm h a]
  join_closed i {α} f hf := by
    change M.le ((ψ.leg i).toFun ((S.frm i).sSup f)) b
    rw [(ψ.leg i).map_sSup]
    exact M.sSup_le _ _ hf

lemma valge (ψ : FrameCocone S M) {U : CIdeal S} {i a} (h : U.mem i a) :
    M.le ((ψ.leg i).toFun a) (val ψ U) :=
  M.le_sSup (fun p : pts U => (ψ.leg p.1.1).toFun p.1.2) ⟨⟨i,a⟩,h⟩

lemma valle (ψ : FrameCocone S M) {U : CIdeal S} {b : M.Carrier} :
    M.le (val ψ U) b ↔ sub U (pre ψ b) :=
  ⟨fun h _ _ ha => M.le_trans (valge ψ ha) h,
    fun h => M.sSup_le _ _ (fun p => h _ _ p.2)⟩

lemma valp (ψ : FrameCocone S M) (i : I.Idx) (a : (S.frm i).Carrier) :
    val ψ (principal i a) = (ψ.leg i).toFun a :=
  M.le_antisymm (valle ψ |>.mpr (pSub.mpr (M.le_refl _))) (valge ψ (pself i a))

lemma valmono (ψ : FrameCocone S M) {U V : CIdeal S} (h : sub U V) :
    M.le (val ψ U) (val ψ V) :=
  (valle ψ).mpr (fun i a ha => valge ψ (h i a ha))

def lift (ψ : FrameCocone S M) : FrameHom (idealFrame S) M where
  toFun := val ψ
  map_top := by
    obtain ⟨i⟩ := I.nonempty
    apply M.le_antisymm (M.le_top _)
    have h := valge ψ (U := (idealFrame S).top) (i := i) (a := (S.frm i).top)
      (fun U hU => hU i _ trivial)
    rwa [(ψ.leg i).map_top] at h
  map_inf U V := by
    change val ψ (meet U V) = M.inf (val ψ U) (val ψ V)
    apply M.le_antisymm
    · exact M.le_inf (valmono ψ (fun _ _ h => h.1)) (valmono ψ (fun _ _ h => h.2))
    · apply M.le_trans (M.inf_sSup _ _)
      apply M.sSup_le
      intro q
      rw [infcomm]
      apply M.le_trans (M.inf_sSup _ _)
      apply M.sSup_le
      intro p
      obtain ⟨⟨i,a⟩,ha⟩ := p
      obtain ⟨⟨j,b⟩,hb⟩ := q
      obtain ⟨k, hi, hj⟩ := I.directed i j
      have hc : (meet U V).mem k ((S.frm k).inf ((S.trans hi).toFun a) ((S.trans hj).toFun b)) :=
        ⟨U.down ((S.frm k).inf_le_left ..) ((U.compat hi a).mpr ha),
          V.down ((S.frm k).inf_le_right ..) ((V.compat hj b).mpr hb)⟩
      have h := valge ψ hc
      rw [(ψ.leg k).map_inf, ψ.comm, ψ.comm] at h
      rw [infcomm]
      exact h
  map_sSup f := by
    change val ψ (join f) = M.sSup (fun x => val ψ (f x))
    apply M.le_antisymm
    · apply (valle ψ).mpr
      apply joinle
      intro x
      exact (valle ψ).mp (M.le_sSup (fun x => val ψ (f x)) x)
    · exact M.sSup_le _ _ (fun x => valmono ψ (lejoin f x))

lemma decomp (U : CIdeal S) :
    U = join (fun p : pts U => principal p.1.1 p.1.2) := by
  apply ext
  · intro i a h
    exact lejoin (fun p : pts U => principal p.1.1 p.1.2) ⟨⟨i,a⟩,h⟩ i a (pself i a)
  · exact joinle _ _ (fun p => pSub.mpr p.2)

lemma homExt {f g : FrameHom L M} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma colim : IsFrameColimit S (idealFrame S) cone := by
  intro M ψ
  refine ⟨lift ψ, valp ψ, ?_⟩
  intro other ho
  have he : other.toFun = (lift ψ).toFun := by
    funext U
    change CIdeal S at U
    have h := congrArg other.toFun (decomp U)
    change other.toFun U = other.toFun ((idealFrame S).sSup (fun p : pts U => principal p.1.1 p.1.2)) at h
    have hh := other.map_sSup (fun p : pts U => principal p.1.1 p.1.2)
    exact h.trans (hh.trans (congrArg (fun f : pts U → M.Carrier => M.sSup f) (funext fun p => ho p.1.1 p.1.2)))
  exact homExt he

lemma criterion {L : Frame} {κ : FrameCocone S L} (h : IsFrameColimit S L κ) :
    NonDegenerate L ↔ ∃ M : Frame, NonDegenerate M ∧ Nonempty (FrameCocone S M) := by
  constructor
  · exact fun hn => ⟨L, hn, ⟨κ⟩⟩
  · rintro ⟨M, hn, ⟨ψ⟩⟩ e
    obtain ⟨u, _, _⟩ := h M ψ
    apply hn
    rw [← mapbot u, ← u.map_top, e]

lemma idealcrit : NonDegenerate (idealFrame S) ↔
    ¬ ∀ (i : I.Idx) (U : CIdeal S), U.mem i (S.frm i).top := by
  constructor
  · intro h ht
    apply h
    apply ext ((idealFrame S).bot_le _)
    intro i a _ U _
    exact U.down ((S.frm i).le_top _) (ht i U)
  · intro h e
    apply h
    intro i U
    have ht : (idealFrame S).top.mem i (S.frm i).top := fun V hV => hV i _ trivial
    rw [← e] at ht
    exact ht U (fun _ _ h => h.elim)

def zeroIdeal (h : HasDenseTransitions S) : CIdeal S where
  mem i a := a = (S.frm i).bot
  down hab hb := (S.frm _).le_antisymm (hb ▸ hab) ((S.frm _).bot_le _)
  compat hij a := ⟨h hij a, fun e => e ▸ mapbot (S.trans hij)⟩
  join_closed i {α} f hf := (S.frm i).le_antisymm ((S.frm i).sSup_le _ _
    (fun x => (hf x).symm ▸ (S.frm i).le_refl _)) ((S.frm i).bot_le _)

lemma dense (hn : ∀ i, NonDegenerate (S.frm i)) (hd : HasDenseTransitions S)
    (L : Frame) (κ : FrameCocone S L) (hc : IsFrameColimit S L κ) : NonDegenerate L := by
  apply (criterion hc).mpr
  refine ⟨idealFrame S, idealcrit.mpr ?_, ⟨cone⟩⟩
  intro h
  obtain ⟨i⟩ := I.nonempty
  exact hn i (h i (zeroIdeal hd)).symm

lemma powerND (A : Type) (a : A) : NonDegenerate (powersetFrame A) :=
  fun h => (Eq.mp (congrFun h a).symm trivial : False)

lemma dn : ∀ n : Nat, NonDegenerate (denseNatSystem.frm n) :=
  fun n => powerND _ ⟨0, Nat.pow_pos (by decide)⟩
lemma dd : HasDenseTransitions denseNatSystem := by
  intro i j
  change Nat at i j
  intro h U e
  change i ≤ j at h
  funext x
  change Fin (2 ^ i) at x
  apply propext
  constructor
  · intro hx
    have hp : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h
    let y : Fin (2 ^ j) := ⟨x.val, Nat.lt_of_lt_of_le x.isLt hp⟩
    have he := congrFun e y
    change U ⟨x.val % 2 ^ i, _⟩ = False at he
    rw [show (⟨x.val % 2 ^ i, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ i)) = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] at he
    exact (Eq.mp he hx : False)
  · exact False.elim

lemma tn : ∀ n : Nat, NonDegenerate (tailNatSystem.frm n) :=
  fun n => powerND _ ⟨n, Nat.le_refl n⟩

lemma tail (L : Frame) (κ : FrameCocone tailNatSystem L) : ¬ NonDegenerate L := by
  intro hn
  let A := {k : Nat // 0 ≤ k}
  let f : A → A → Prop := fun x y => y = x
  have ht : (tailNatSystem.frm (0 : Nat)).sSup f = (tailNatSystem.frm (0 : Nat)).top := by
    funext y
    exact propext ⟨fun _ => trivial, fun _ => ⟨y, rfl⟩⟩
  have hb (x : A) : (κ.leg (0 : Nat)).toFun (f x) = L.bot := by
    have h : natPoset.le (0 : Nat) (x.val + 1) := Nat.zero_le _
    have he : (tailNatSystem.trans h).toFun (f x) = (tailNatSystem.frm (x.val + 1)).bot := by
      funext y
      apply propext
      constructor
      · intro hy
        have hh := congrArg Subtype.val hy
        have hy' := y.property
        change y.val = x.val at hh
        change x.val + 1 ≤ y.val at hy'
        omega
      · exact False.elim
    exact (κ.comm h (f x)).symm.trans ((congrArg (κ.leg (x.val + 1 : Nat)).toFun he).trans (mapbot _))
  apply hn
  calc
    L.bot = L.sSup (fun x : A => (κ.leg (0 : Nat)).toFun (f x)) :=
      L.le_antisymm (L.bot_le _) (L.sSup_le _ _ (fun x => (hb x).symm ▸ L.le_refl _))
    _ = (κ.leg (0 : Nat)).toFun ((tailNatSystem.frm (0 : Nat)).sSup f) := ((κ.leg (0 : Nat)).map_sSup f).symm
    _ = (κ.leg (0 : Nat)).toFun (tailNatSystem.frm (0 : Nat)).top := congrArg _ ht
    _ = L.top := (κ.leg (0 : Nat)).map_top

end OMA.P_mo_171629
open OMA.P_mo_171629

theorem OMA.solution : type_of% @OMA.S_mo_171629.main := by
  refine ⟨?_, ?_, ⟨dn,dd,?_⟩, ⟨tn,?_⟩⟩
  · intro I S
    exact ⟨idealFrame S, cone, colim, criterion colim, idealcrit⟩
  · exact fun I S => dense
  · exact ⟨idealFrame denseNatSystem, cone, colim, dense dn dd _ _ colim⟩
  · exact fun L κ _ => tail L κ
