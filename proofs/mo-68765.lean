import OMAStatements.S_mo_68765
import Mathlib

namespace OMA_H_S
open OMA.S_mo_68765

lemma tri {n : ℕ} (d : Directing n) (i j k : Fin n) (h1 : i < j) (h2 : j < k) :
    Odd ((if d.dir j i then 1 else 0) + (if d.dir k j then 1 else 0) +
      (if d.dir i k then 1 else 0)) ↔ xor (xor (d.dir i j) (d.dir j k)) (d.dir i k) = true := by
  rw [d.antisymm i j h1.ne, d.antisymm j k h2.ne]
  cases d.dir i j <;> cases d.dir j k <;> cases d.dir i k <;> simp [Nat.odd_iff]

lemma cob {n : ℕ} (hn : 1 ≤ n) (d : Directing n) :
    IsClockwiseDirecting n d ↔
        ∃ f : Fin n → Bool, ∀ i j : Fin n, i ≠ j →
          d.dir i j = xor (decide (i < j)) (xor (f i) (f j)) := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, hn⟩, rfl⟩
    have hlt : ∀ i : Fin n, i ≠ z → z < i := by
      intro i hi
      have : i.val ≠ z.val := fun e => hi (Fin.ext e)
      exact Fin.lt_def.mpr (by omega)
    refine ⟨fun i => if i = z then false else !(d.dir z i), ?_⟩
    have key : ∀ i j : Fin n, i ≠ z → i < j →
        d.dir i j = xor true (xor (!(d.dir z i)) (!(d.dir z j))) := by
      intro i j hi hij
      have := (tri d z i j (hlt i hi) hij).1 (h z i j (hlt i hi) hij)
      revert this
      cases d.dir z i <;> cases d.dir i j <;> cases d.dir z j <;> simp
    intro i j hij
    by_cases hi : i = z
    · subst hi
      have hj : j ≠ i := hij.symm
      simp [hj, hlt j hj]
    by_cases hj : j = z
    · subst hj
      have h1 : ¬ i < j := not_lt.mpr (hlt i hi).le
      rw [d.antisymm j i hij.symm]
      simp [hi, h1]
    rcases lt_or_gt_of_ne hij with l | l
    · simp only [if_neg hi, if_neg hj, l, decide_true]
      exact key i j hi l
    · have h1 : ¬ i < j := not_lt.mpr l.le
      rw [d.antisymm j i hij.symm, key j i hj l]
      simp only [if_neg hi, if_neg hj, h1, decide_false]
      cases d.dir z i <;> cases d.dir z j <;> rfl
  · rintro ⟨f, hf⟩ i j k h1 h2
    rw [tri d i j k h1 h2, hf i j h1.ne, hf j k h2.ne, hf i k (h1.trans h2).ne]
    simp only [h1, h2, h1.trans h2, decide_true]
    cases f i <;> cases f j <;> cases f k <;> rfl

def res (n : ℕ) (d : ClockwiseDirecting n) (i : Fin (n - 1)) : Bool :=
  d.1.dir ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

lemma ext' {n : ℕ} (d e : Directing n) (h : ∀ i j, i ≠ j → d.dir i j = e.dir i j) : d = e := by
  have : d.dir = e.dir := by
    funext i j
    by_cases hij : i = j
    · subst hij; rw [d.diag, e.diag]
    · exact h i j hij
  cases d; cases e; cases this; rfl

lemma res_bij (n : ℕ) (hn : 1 ≤ n) : Function.Bijective (res n) := by
  constructor
  · intro d e h
    obtain ⟨f, hf⟩ := (cob hn d.1).1 d.2
    obtain ⟨g, hg⟩ := (cob hn e.1).1 e.2
    have key : ∀ m (hm : m < n), xor (f ⟨m, hm⟩) (g ⟨m, hm⟩) = xor (f ⟨0, hn⟩) (g ⟨0, hn⟩) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [← ih (by omega)]
        have h1 := congrFun h ⟨m, by omega⟩
        have ne : (⟨m, by omega⟩ : Fin n) ≠ ⟨m+1, hm⟩ := by
          intro c; have := congrArg Fin.val c; simp at this
        simp only [res] at h1
        rw [hf _ _ ne, hg _ _ ne] at h1
        revert h1
        generalize decide ((⟨m, by omega⟩ : Fin n) < ⟨m+1, hm⟩) = b
        cases b <;> cases f ⟨m, by omega⟩ <;> cases g ⟨m, by omega⟩ <;> cases f ⟨m+1, hm⟩ <;> cases g ⟨m+1, hm⟩ <;> simp
    apply Subtype.ext
    apply ext'
    intro i j hij
    rw [hf i j hij, hg i j hij]
    have a := key i.val i.isLt
    have b := key j.val j.isLt
    simp only [Fin.eta] at a b
    have c := a.trans b.symm
    revert c
    generalize decide (i < j) = t
    cases t <;> cases f i <;> cases f j <;> cases g i <;> cases g j <;> simp
  · intro c
    let F : ℕ → Bool := fun m => Nat.rec false (fun k p => xor p (if h : k < n - 1 then !(c ⟨k, h⟩) else false)) m
    let d : Directing n :=
      { dir := fun i j => if i = j then false else xor (decide (i < j)) (xor (F i.val) (F j.val))
        diag := fun i => if_pos rfl
        antisymm := fun i j hij => by
          rw [if_neg hij, if_neg hij.symm]
          rcases lt_or_gt_of_ne hij with l | l
          · simp only [l, not_lt.mpr l.le, decide_true, decide_false]
            cases F i.val <;> cases F j.val <;> rfl
          · simp only [l, not_lt.mpr l.le, decide_true, decide_false]
            cases F i.val <;> cases F j.val <;> rfl }
    have hd : IsClockwiseDirecting n d :=
      (cob hn d).2 ⟨fun i => F i.val, fun i j hij => if_neg hij⟩
    refine ⟨⟨d, hd⟩, ?_⟩
    funext i
    have ne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val+1, by omega⟩ := by
      intro c; have := congrArg Fin.val c; simp at this
    have l : (⟨i.val, by omega⟩ : Fin n) < ⟨i.val+1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    have hF : F (i.val+1) = xor (F i.val) (!(c i)) := by
      show xor (F i.val) (if h : i.val < n - 1 then !(c ⟨i.val, h⟩) else false) = _
      rw [dif_pos i.isLt]
    show (if _ then _ else _) = _
    rw [if_neg ne]
    simp only [l, decide_true, hF]
    cases F i.val <;> cases c i <;> rfl

lemma card_cw (n : ℕ) (hn : 1 ≤ n) : Nat.card (ClockwiseDirecting n) = 2 ^ (n - 1) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (res_bij n hn))]
  simp

end OMA_H_S

open OMA.S_mo_68765 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_68765.main := by
  refine ⟨?_, fun n hn d => cob hn d, fun n hn => ⟨card_cw n hn, res_bij n hn⟩, ?_, ?_⟩
  · intro n hn d h
    obtain ⟨f, hf⟩ := (cob hn d).1 h
    rw [cob hn]
    let σ : Fin n → Fin n := fun x => ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hσ : ∀ x : Fin n, (σ x).val = if x.val + 1 = n then 0 else x.val + 1 := by
      intro x
      show (x.val + 1) % n = _
      split
      · rename_i e; rw [e, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun i => xor (f (σ i)) (decide (i.val + 1 = n)), fun i j hij => ?_⟩
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hi := i.isLt
    have hj := j.isLt
    have ne : σ i ≠ σ j := by
      intro e
      have := congrArg Fin.val e
      rw [hσ, hσ] at this
      split at this <;> split at this <;> omega
    show d.dir (σ i) (σ j) = _
    rw [hf _ _ ne]
    have : decide (σ i < σ j) = xor (decide (i < j)) (xor (decide (i.val + 1 = n)) (decide (j.val + 1 = n))) := by
      simp only [Fin.lt_def, hσ]
      by_cases a : i.val + 1 = n
      · have b : ¬ j.val + 1 = n := by omega
        have c : ¬ i.val < j.val := by omega
        simp [a, b, c]
      · by_cases b : j.val + 1 = n
        · have c : i.val < j.val := by omega
          simp [a, b, c]
        · simp [a, b]
    rw [this]
    dsimp only
    cases decide (i < j) <;> cases f (σ i) <;> cases f (σ j) <;> cases decide (i.val + 1 = n) <;> cases decide (j.val + 1 = n) <;> rfl
  · intro n hn3
    have hn : 1 ≤ n := by omega
    refine (fun hb => ⟨hb, (Nat.card_congr (Equiv.ofBijective _ hb)).symm.trans (card_cw n hn)⟩) ?_
    have fanc : ∀ i : Fin (n-1), IsFanArc n ⟨i.val, by omega⟩ ⟨i.val+1, by omega⟩ := by
      intro i
      refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
      intro c; have := congrArg Fin.val c; simp at this
    constructor
    · intro d e h
      apply (res_bij n hn).1
      funext i
      have := congrFun (congrFun (congrArg FanClockwiseDirecting.dir h) ⟨i.val, by omega⟩) ⟨i.val+1, by omega⟩
      dsimp only at this
      rwa [if_pos (fanc i), if_pos (fanc i)] at this
    · intro G
      obtain ⟨d, hd⟩ := (res_bij n hn).2 (fun i => G.dir ⟨i.val, by omega⟩ ⟨i.val+1, by omega⟩)
      have cons : ∀ (m : ℕ) (h : m + 1 < n), d.1.dir ⟨m, by omega⟩ ⟨m+1, h⟩ = G.dir ⟨m, by omega⟩ ⟨m+1, h⟩ :=
        fun m h => congrFun hd ⟨m, by omega⟩
      have fa : ∀ (i j : Fin n), IsFanArc n i j → d.1.dir i j = G.dir i j → d.1.dir j i = G.dir j i := by
        intro i j h e
        rw [d.1.antisymm i j h.1, G.antisymm i j h, e]
      have ne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun a b h c => h (congrArg Fin.val c)
      have zero : ∀ (m : ℕ) (h : m < n), 1 ≤ m → d.1.dir ⟨0, by omega⟩ ⟨m, h⟩ = G.dir ⟨0, by omega⟩ ⟨m, h⟩ := by
        intro m
        induction m with
        | zero => intro _ c; omega
        | succ m ih =>
          intro h _
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact cons 0 h
          have a1 : IsFanArc n ⟨0, by omega⟩ ⟨m, by omega⟩ :=
            ⟨ne _ _ (by simp; omega), Or.inl rfl⟩
          have a2 : IsFanArc n ⟨m, by omega⟩ ⟨m+1, h⟩ :=
            ⟨ne _ _ (by simp), Or.inr (Or.inr (Or.inl rfl))⟩
          have e1 := fa _ _ a1 (ih (by omega) hm)
          have e2 := fa _ _ a2 (cons m h)
          have p := G.fan_odd m hm h
          have q := d.2 ⟨0, by omega⟩ ⟨m, by omega⟩ ⟨m+1, h⟩ (Fin.mk_lt_mk.mpr hm) (Fin.mk_lt_mk.mpr (by omega))
          rw [e1, e2] at q
          revert p q
          generalize G.dir ⟨m, by omega⟩ ⟨0, by omega⟩ = x
          generalize G.dir ⟨m+1, h⟩ ⟨m, by omega⟩ = y
          generalize d.1.dir ⟨0, by omega⟩ ⟨m+1, h⟩ = u
          generalize G.dir ⟨0, by omega⟩ ⟨m+1, h⟩ = v
          cases x <;> cases y <;> cases u <;> cases v <;> simp [Nat.odd_iff]
      have all : ∀ i j : Fin n, IsFanArc n i j → d.1.dir i j = G.dir i j := by
        intro i j h
        have hij : i.val ≠ j.val := fun c => h.1 (Fin.ext c)
        obtain ⟨i, hi⟩ := i
        obtain ⟨j, hj⟩ := j
        simp only at hij
        rcases h.2 with c | c | c | c <;> simp only at c
        · subst c
          exact zero j hj (by omega)
        · subst c
          exact fa _ _ ⟨h.1.symm, Or.inl rfl⟩ (zero i hi (by omega))
        · subst c
          exact cons i hj
        · subst c
          exact fa _ _ ⟨h.1.symm, Or.inr (Or.inr (Or.inl rfl))⟩ (cons j hi)
      refine ⟨d, ?_⟩
      have : (fun i j => if IsFanArc n i j then d.1.dir i j else false) = G.dir := by
        funext i j
        split
        · exact all i j ‹_›
        · exact (G.off i j ‹_›).symm
      cases G
      cases this
      rfl
  · have hc : ContractibleSpace D2 := by
      have e : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
      have : ContractibleSpace ({z : ℂ | ‖z‖ ≤ 1}) := by
        rw [e]
        exact (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0, by simp⟩
      exact this
    have s : Subsingleton (FundamentalGroup D2 ⟨0, by simp⟩) := by
      unfold FundamentalGroup
      infer_instance
    have one : Nat.card (FundamentalGroup D2 ⟨0, by simp⟩ →* Multiplicative (ZMod 2)) = 1 := by
      have : Subsingleton (FundamentalGroup D2 ⟨0, by simp⟩ →* Multiplicative (ZMod 2)) :=
        ⟨fun a b => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
      exact Nat.card_of_subsingleton 1
    refine ⟨hc, one, fun n hn => ?_⟩
    rw [one, card_cw n (by omega)]
    exact Nat.one_lt_two_pow (by omega)
