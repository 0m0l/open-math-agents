import OMAStatements.S_mo_507499
import Mathlib.Data.Nat.Find

open OMA.S_mo_507499

namespace Runs

lemma same {M : ITTM} {a b : Cfg M} (hs : a.state = b.state)
    (hh : a.head = b.head) (ht : ∀ i, a.tape i = true ↔ b.tape i = true) : a = b := by
  have he : a.tape = b.tape := by
    funext i
    specialize ht i
    cases ha : a.tape i <;> cases hb : b.tape i <;> simp_all
  cases a
  cases b
  simp_all

lemma agree (M : ITTM) (y : Nat → Bool) (A B : StageOrder) (e : InitSeg A B)
    (f : A.α → Cfg M) (g : B.α → Cfg M)
    (hf : IsValidComp M y A f) (hg : IsValidComp M y B g) :
    ∀ x, g (e.toFun x) = f x := by
  have back {x y} (h : B.lt (e.toFun x) (e.toFun y)) : A.lt x y := by
    rcases A.trichotomy x y with l | rfl | l
    · exact l
    · exact (B.irrefl _ h).elim
    · exact (B.irrefl _ (B.trans h (e.strictMono l))).elim
  have z : e.toFun A.zero = B.zero := by
    rcases B.zero_le (e.toFun A.zero) with h | h
    · exact h
    obtain ⟨x, hx⟩ := e.downClosed h
    rw [← hx] at h
    rcases A.zero_le x with rfl | l
    · exact (B.irrefl _ h).elim
    · exact (A.irrefl _ (A.trans l (back h))).elim
  intro x
  induction x using A.wf.induction with
  | h x ih =>
    by_cases hz : x = A.zero
    · rw [hz, z, hf.1, hg.1]
    by_cases h : ∃ s, IsSucc A s x
    · obtain ⟨s, hs⟩ := h
      have hb : IsSucc B (e.toFun s) (e.toFun x) := by
        refine ⟨e.strictMono hs.1, ?_⟩
        intro u hu ux
        obtain ⟨v, rfl⟩ := e.downClosed ux
        exact hs.2 v (back hu) (back ux)
      rw [hg.2.1 _ _ hb, hf.2.1 _ _ hs, ih s hs.1]
    have la : IsLimit A x := ⟨hz, fun s hs => h ⟨s, hs⟩⟩
    have lb : IsLimit B (e.toFun x) := by
      refine ⟨?_, ?_⟩
      · intro he
        have l := e.strictMono ((A.zero_le x).resolve_left hz)
        rw [z, he] at l
        exact B.irrefl _ l
      intro u hu
      obtain ⟨s, rfl⟩ := e.downClosed hu.1
      exact la.2 s ⟨back hu.1, fun v sv vx => hu.2 _ (e.strictMono sv) (e.strictMono vx)⟩
    obtain ⟨sa, ha, ta⟩ := hf.2.2 x la
    obtain ⟨sb, hb, tb⟩ := hg.2.2 _ lb
    refine same (sb.trans sa.symm) (hb.trans ha.symm) fun i => ?_
    rw [tb i, ta i]
    constructor
    · intro p s hs
      obtain ⟨u, su, ux, hu⟩ := p _ (e.strictMono hs)
      obtain ⟨v, rfl⟩ := e.downClosed ux
      rw [ih v (back ux)] at hu
      refine ⟨v, ?_, back ux, hu⟩
      rcases su with eq | lt
      · rcases A.trichotomy s v with l | eq' | l
        · exact Or.inr l
        · exact Or.inl eq'
        · have bad := e.strictMono l
          rw [eq] at bad
          exact (B.irrefl _ bad).elim
      · exact Or.inr (back lt)
    · intro p u ux
      obtain ⟨s, rfl⟩ := e.downClosed ux
      obtain ⟨v, sv, vx, hv⟩ := p s (back ux)
      exact ⟨e.toFun v, sv.imp (congrArg e.toFun) (fun l => e.strictMono l),
        e.strictMono vx, by rw [ih v vx, hv]⟩

lemma uniq (M : ITTM) (y : Nat → Bool) (O : StageOrder) (f g : O.α → Cfg M)
    (hf : IsValidComp M y O f) (hg : IsValidComp M y O g) : ∀ t, f t = g t :=
  agree M y O O ⟨id, fun h => h, fun {_x z} _ => ⟨z, rfl⟩⟩ g f hg hf

lemma stable (M : ITTM) (y : Nat → Bool) (O : StageOrder) (cfg : O.α → Cfg M)
    (seq : Nat → O.α) (lim : O.α)
    (hc : IsValidComp M y O cfg)
    (hr : IsStrongRepeat M O cfg (seq 0) (seq 1))
    (hp : IsPeriodicBlockSeq O seq lim)
    (hb : RepeatsFirstBlock M O cfg seq) :
    cfg lim = cfg (seq 0) ∧
    ((∀ u, O.lt u (seq 1) → (cfg u).state ≠ M.qHalt) →
      ∀ u, O.le u lim → (cfg u).state ≠ M.qHalt) := by
  have ll : IsLimit O lim := by
    constructor
    · intro he
      have l := hp.2.1 0
      rw [he] at l
      rcases O.zero_le (seq 0) with h | h
      · rw [h] at l
        exact O.irrefl _ l
      · exact O.irrefl _ (O.trans h l)
    · intro s hs
      obtain ⟨k, hk⟩ := hp.2.2 s hs.1
      exact hs.2 _ hk (hp.2.1 k)
  have cover (u) (hu : O.lt u lim) (lo : O.le (seq 0) u) :
      ∃ v, O.le (seq 0) v ∧ O.lt v (seq 1) ∧
        (cfg u).tape = (cfg v).tape ∧ (cfg u).state = (cfg v).state := by
    obtain ⟨k, hk⟩ := hp.2.2 u hu
    induction k with
    | zero =>
      rcases lo with h | h
      · rw [h] at hk
        exact (O.irrefl _ hk).elim
      · exact (O.irrefl _ (O.trans h hk)).elim
    | succ k ih =>
      rcases O.trichotomy u (seq k) with l | h | l
      · exact ih l
      · exact (hb k).2 u (.inl h.symm) hk
      · exact (hb k).2 u (.inr l) hk
  obtain ⟨s, h, t⟩ := hc.2.2 lim ll
  obtain ⟨s', h', _⟩ := hc.2.2 _ hr.1
  have eq : cfg lim = cfg (seq 0) := by
    refine same (s.trans s'.symm) (h.trans h'.symm) fun i => ?_
    rw [t i]
    constructor
    · intro p
      obtain ⟨u, lo, hu, bit⟩ := p _ (hp.2.1 0)
      obtain ⟨v, lv, hv, tv, _⟩ := cover u hu lo
      cases hi : (cfg (seq 0)).tape i with
      | true => rfl
      | false =>
        rw [tv, hr.2.2.2.2 i hi v lv hv] at bit
        contradiction
    · intro hi u hu
      obtain ⟨k, hk⟩ := hp.2.2 u hu
      exact ⟨seq k, .inr hk, hp.2.1 k, by rw [(hb k).1, hi]⟩
  refine ⟨eq, ?_⟩
  intro p u hu
  rcases hu with rfl | l
  · rw [eq]
    exact p _ (hp.1 0)
  rcases O.trichotomy u (seq 0) with lt | he | gt
  · exact p _ (O.trans lt (hp.1 0))
  · exact p _ (he.symm ▸ hp.1 0 : O.lt u (seq 1))
  obtain ⟨v, _, hv, _, sv⟩ := cover u l (.inr gt)
  rw [sv]
  exact p v hv

lemma predEq {O : StageOrder} {a b t : O.α} (ha : IsSucc O a t) (hb : IsSucc O b t) :
    a = b := by
  rcases O.trichotomy a b with l | e | l
  · exact (ha.2 _ l hb.1).elim
  · exact e
  · exact (hb.2 _ l ha.1).elim

section Flash
open Omega2Plus2

def flash : Omega2Plus2 → Cfg flashMachine
  | pair _ 0 => initCfg flashMachine (fun _ => false)
  | pair _ 1 => ⟨⟨1, by decide⟩, 0, fun i => decide (i = 0)⟩
  | pair _ (_ + 2) => ⟨⟨2, by decide⟩, 0, fun _ => false⟩
  | top0 => ⟨flashMachine.qLim, 0, fun i => decide (i = 0)⟩
  | top1 => stepCfg flashMachine ⟨flashMachine.qLim, 0, fun i => decide (i = 0)⟩

lemma nextPair (a b : Nat) : IsSucc omega2Plus2Order (pair a b) (pair a (b+1)) := by
  refine ⟨Or.inr ⟨rfl, Nat.lt_succ_self _⟩, ?_⟩
  intro u
  cases u <;> simp [omega2Plus2Order, omega2Plus2Lt]
  omega

lemma lastStep : IsSucc omega2Plus2Order top0 top1 := by
  refine ⟨trivial, ?_⟩
  intro u
  cases u <;> simp [omega2Plus2Order, omega2Plus2Lt]

lemma rowLim (a : Nat) : IsLimit omega2Plus2Order (pair (a+1) 0) := by
  refine ⟨by simp [omega2Plus2Order], ?_⟩
  intro s hs
  have l := hs.1
  cases s with
  | pair c d =>
    apply hs.2 _ (nextPair c d).1
    simp [omega2Plus2Order, omega2Plus2Lt] at l ⊢
    exact l
  | top0 | top1 => exact l

lemma lastLim : IsLimit omega2Plus2Order top0 := by
  refine ⟨by simp [omega2Plus2Order], ?_⟩
  intro s hs
  cases s with
  | pair c d => exact hs.2 _ (nextPair c d).1 trivial
  | top0 | top1 => exact hs.1

lemma flashStep (a b : Nat) :
    flash (pair a (b+1)) = stepCfg flashMachine (flash (pair a b)) := by
  cases b with
  | zero =>
    refine same rfl rfl ?_
    intro i
    change decide (i = 0) = true ↔ writeTape (fun _ => false) 0 true i = true
    simp [writeTape]
  | succ b =>
    cases b <;> refine same rfl rfl ?_ <;> intro i
    · change false = true ↔ writeTape (fun j => decide (j = 0)) 0 false i = true
      by_cases hi : i = 0 <;> simp [writeTape, hi]
    · change false = true ↔ writeTape (fun _ => false) 0 false i = true
      simp [writeTape]

lemma flashValid : IsValidComp flashMachine (fun _ => false) omega2Plus2Order flash := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s t hs
    cases t with
    | pair a b =>
      cases b with
      | zero =>
        cases a with
        | zero =>
          have l := hs.1
          cases s <;> simp [omega2Plus2Order, omega2Plus2Lt] at l
        | succ a => exact ((rowLim a).2 _ hs).elim
      | succ b =>
        rw [predEq hs (nextPair a b)]
        exact flashStep a b
    | top0 => exact (lastLim.2 _ hs).elim
    | top1 => rw [predEq hs lastStep]; rfl
  · intro t ht
    cases t with
    | top1 => exact (ht.2 _ lastStep).elim
    | pair a b =>
      cases b with
      | succ b => exact (ht.2 _ (nextPair a b)).elim
      | zero =>
        cases a with
        | zero => exact (ht.1 rfl).elim
        | succ a =>
          refine ⟨rfl, rfl, fun i => ⟨fun h => False.elim (Bool.false_ne_true h), ?_⟩⟩
          intro p
          obtain ⟨u, lo, hi, bit⟩ := p (pair a 2) (Or.inl (Nat.lt_succ_self _))
          cases u with
          | pair c d =>
            have hd : 2 ≤ d := by
              simp [StageOrder.le, omega2Plus2Order, omega2Plus2Lt] at lo hi
              omega
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
            rw [Nat.add_comm] at bit
            exact (Bool.false_ne_true bit).elim
          | top0 | top1 => exact False.elim hi
    | top0 =>
      refine ⟨rfl, rfl, fun i => ?_⟩
      change decide (i = 0) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · rintro rfl s hs
        cases s with
        | pair c d => exact ⟨pair (c+1) 1, .inr (Or.inl (Nat.lt_succ_self _)), trivial, rfl⟩
        | top0 | top1 => exact False.elim hs
      · intro p
        obtain ⟨u, _, hu, bit⟩ := p (pair 0 0) trivial
        cases u with
        | pair c d =>
          cases d with
          | zero => exact (Bool.false_ne_true bit).elim
          | succ d =>
            cases d with
            | zero => exact of_decide_eq_true bit
            | succ d => exact (Bool.false_ne_true bit).elim
        | top0 | top1 => exact False.elim hu
end Flash

section Search
open OmegaPlus1

def run (y : Nat → Bool) : Nat → Cfg searchMachine
  | 0 => initCfg searchMachine y
  | n+1 => stepCfg searchMachine (run y n)

lemma scanning (y : Nat → Bool) (n : Nat) (h : ∀ i, i < n → y i ≠ true) :
    run y n = ⟨searchMachine.q0, n, y⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : y n = false := Bool.eq_false_iff.mpr (h n (Nat.lt_succ_self _))
    rw [run, ih (fun i hi => h i (by omega))]
    have hw : writeTape y n false = y := by
      funext i
      by_cases e : i = n <;> simp [writeTape, e, hn]
    simp [stepCfg, searchMachine, hn, moveHead, hw]

def fill : Fin searchMachine.nState := ⟨1, by decide⟩

lemma filling (y : Nat → Bool) (n : Nat) (h : (run y n).state = fill) (k : Nat) :
    (run y (n+k)).state = fill ∧ (run y (n+k)).head = (run y n).head - k := by
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    rw [Nat.add_succ, run]
    simp [stepCfg, ih.1, fill, searchMachine, moveHead, ih.2, Nat.sub_sub]

lemma output (y : Nat → Bool) :
    (∀ n, ∃ m, n ≤ m ∧ (run y m).tape 0 = true) ↔ ∃ i, y i = true := by
  constructor
  · intro p
    obtain ⟨m, _, hm⟩ := p 0
    by_contra h
    rw [scanning y m (fun i _ hi => h ⟨i, hi⟩)] at hm
    exact h ⟨0, hm⟩
  · intro p n
    let j := Nat.find p
    have hj : y j = true := Nat.find_spec p
    have hs : (run y (j+1)).state = fill := by
      rw [run, scanning y j (fun _ hi => Nat.find_min p hi)]
      simp [stepCfg, searchMachine, hj, fill]
    let k := (run y (j+1)).head + n
    obtain ⟨st, hd⟩ := filling y _ hs k
    have hz : (run y (j+1+k)).head = 0 := hd.trans (Nat.sub_eq_zero_of_le (Nat.le_add_right _ _))
    refine ⟨j+1+k+1, by unfold k; omega, ?_⟩
    rw [run]
    simp [stepCfg, st, hz, fill, searchMachine, writeTape]

lemma nextFin (n : Nat) : IsSucc omegaPlus1Order (fin n) (fin (n+1)) := by
  refine ⟨Nat.lt_succ_self _, ?_⟩
  intro u
  cases u <;> simp [omegaPlus1Order, omegaPlus1Lt]
  omega

lemma search (y : Nat → Bool) :
    ∃ cfg : OmegaPlus1 → Cfg searchMachine,
      IsValidComp searchMachine y omegaPlus1Order cfg ∧
      (cfg top).state = searchMachine.qHalt ∧
      ((cfg top).tape 0 = true ↔ ∃ n, y n = true) := by
  classical
  let tape := fun i => decide (∀ n : Nat, ∃ m, n ≤ m ∧ (run y m).tape i = true)
  let cfg : OmegaPlus1 → Cfg searchMachine
    | fin n => run y n
    | top => ⟨searchMachine.qLim, 0, tape⟩
  refine ⟨cfg, ⟨rfl, ?_, ?_⟩, rfl, ?_⟩
  · intro s t hs
    cases t with
    | fin n =>
      cases n with
      | zero =>
        have l := hs.1
        cases s <;> simp [omegaPlus1Order, omegaPlus1Lt] at l
      | succ n =>
        rw [predEq hs (nextFin n)]
        rfl
    | top =>
      cases s with
      | fin n => exact (hs.2 _ (nextFin n).1 trivial).elim
      | top => exact False.elim hs.1
  · intro t ht
    cases t with
    | fin n =>
      cases n with
      | zero => exact (ht.1 rfl).elim
      | succ n => exact (ht.2 _ (nextFin n)).elim
    | top =>
      refine ⟨rfl, rfl, fun i => ?_⟩
      change tape i = true ↔ _
      unfold tape
      rw [decide_eq_true_eq]
      constructor
      · intro p s hs
        cases s with
        | top => exact False.elim hs
        | fin n =>
          obtain ⟨m, le, bit⟩ := p n
          refine ⟨fin m, ?_, trivial, bit⟩
          simp [StageOrder.le, omegaPlus1Order, omegaPlus1Lt]
          omega
      · intro p n
        obtain ⟨u, lo, hi, bit⟩ := p (fin n) trivial
        cases u with
        | top => exact False.elim hi
        | fin m =>
          refine ⟨m, ?_, bit⟩
          simp [StageOrder.le, omegaPlus1Order, omegaPlus1Lt] at lo
          omega
  · change tape 0 = true ↔ _
    unfold tape
    rw [decide_eq_true_eq, output]
end Search
end Runs

open Runs

theorem OMA.solution : type_of% @OMA.S_mo_507499.main := by
  refine ⟨uniq, agree, stable, ⟨flash, flashValid, rowLim 0, rowLim 1, rfl, rfl⟩,
    ?_, ?_, search⟩
  · rintro M y O t P ⟨f, hf⟩
    constructor
    · rintro ⟨g, hg, p⟩ c hc
      rw [uniq M y O c g hc hg t]
      exact p
    · exact fun p => ⟨f, hf, p f hf⟩
  · intro M y O code
    constructor
    · rintro ⟨f, hf, t, ht⟩ g ⟨hg, seq, lim, hr, hp, hb, nh, last⟩
      rw [uniq M y O f g hf hg t] at ht
      exact (stable M y O g seq lim hg hr hp hb).2 nh t (last t) ht
    · intro p
      rcases code with h | ⟨g, hg⟩
      · exact h
      · exact (p g hg).elim
