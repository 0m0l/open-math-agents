import OMAStatements.S_mo_482264

open OMA.S_mo_482264

namespace ConeGrid

-- The first oracle enumerates forced values of cells. Each side marks cells
-- with a row and a proposed target bit.
structure Config where
  a : Bool → ℕ → ℕ → Bool
  b : Bool → ℕ → Bool → ℕ → Bool
  c : Bool → ℕ → Bool

-- Shared cells must carry correct labels, and a marked cell cannot be
-- forced to the value that would serve as evidence on its side.
def Safe (x : Config) : Prop :=
  (∀ k s t, x.a false k s = true → x.a true k t = false) ∧
  (∀ i n p k s, x.b i n p k = true → x.a (!i) k s = false) ∧
  (∀ i n p m q k, x.b i n p k = true → x.b (!i) m q k = true → p = x.c i n)

def Agree (L : ℕ) (x y : Config) : Prop :=
  (∀ i k s, k < L → s < L → x.a i k s = y.a i k s) ∧
  (∀ i n p k, n < L → k < L → x.b i n p k = y.b i n p k) ∧
  (∀ i n, n < L → x.c i n = y.c i n)

theorem agree_refl (L : ℕ) (x : Config) : Agree L x x :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem agree_symm {L : ℕ} {x y : Config} (h : Agree L x y) : Agree L y x :=
  ⟨fun i k s hk hs => (h.1 i k s hk hs).symm,
    fun i n p k hn hk => (h.2.1 i n p k hn hk).symm,
    fun i n hn => (h.2.2 i n hn).symm⟩

theorem agree_trans {L : ℕ} {x y z : Config} (h : Agree L x y) (g : Agree L y z) :
    Agree L x z :=
  ⟨fun i k s hk hs => (h.1 i k s hk hs).trans (g.1 i k s hk hs),
    fun i n p k hn hk => (h.2.1 i n p k hn hk).trans (g.2.1 i n p k hn hk),
    fun i n hn => (h.2.2 i n hn).trans (g.2.2 i n hn)⟩

theorem agree_mono {L M : ℕ} {x y : Config} (h : Agree M x y) (hle : L ≤ M) :
    Agree L x y :=
  ⟨fun i k s hk hs => h.1 i k s (hk.trans_le hle) (hs.trans_le hle),
    fun i n p k hn hk => h.2.1 i n p k (hn.trans_le hle) (hk.trans_le hle),
    fun i n hn => h.2.2 i n (hn.trans_le hle)⟩

def goodZero : {x : Config // Safe x} :=
  ⟨⟨fun _ _ _ => false, fun _ _ _ _ => false, fun _ _ => false⟩, by
    refine ⟨?_, ?_, ?_⟩ <;> simp⟩

def Dense (P : Config → Prop) : Prop :=
  ∀ x L, Safe x → ∃ z M, Safe z ∧ Agree L z x ∧ L < M ∧
    ∀ w, Safe w → Agree M w z → P w

noncomputable def refineAt (R : ℕ → Config → Prop) (hR : ∀ j, Dense (R j))
    (j : ℕ) (v : ℕ × {x : Config // Safe x}) : ℕ × {x : Config // Safe x} :=
  let e := hR j v.2.val v.1 v.2.property
  (Classical.choose (Classical.choose_spec e),
    ⟨Classical.choose e, (Classical.choose_spec (Classical.choose_spec e)).1⟩)

theorem refine_spec (R : ℕ → Config → Prop) (hR : ∀ j, Dense (R j)) (j : ℕ)
    (v : ℕ × {x : Config // Safe x}) :
    let w := refineAt R hR j v
    Agree v.1 w.2.val v.2.val ∧ v.1 < w.1 ∧
      ∀ u, Safe u → Agree w.1 u w.2.val → R j u :=
  (Classical.choose_spec (Classical.choose_spec (hR j v.2.val v.1 v.2.property))).2

-- Successive agreements stabilize each coordinate and preserve consistency.
theorem fusion (R : ℕ → Config → Prop) (hR : ∀ j, Dense (R j)) :
    ∃ x, Safe x ∧ ∀ j, R j x := by
  let seq : ℕ → ℕ × {x : Config // Safe x} :=
    Nat.rec (0, goodZero) (refineAt R hR)
  have step (j : ℕ) :
      Agree (seq j).1 (seq (j+1)).2.val (seq j).2.val ∧
        (seq j).1 < (seq (j+1)).1 ∧
        ∀ u, Safe u → Agree (seq (j+1)).1 u (seq (j+1)).2.val → R j u :=
    refine_spec R hR j (seq j)
  have mono : Monotone (fun j => (seq j).1) :=
    monotone_nat_of_le_succ (fun j => (step j).2.1.le)
  have bound (j : ℕ) : j ≤ (seq j).1 := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (step j).2.1)
  have chain (j k : ℕ) (hjk : j ≤ k) :
      Agree (seq j).1 (seq k).2.val (seq j).2.val := by
    induction k, hjk using Nat.le_induction with
    | base => exact agree_refl _ _
    | succ k hjk ih => exact agree_trans (agree_mono (step k).1 (mono hjk)) ih
  let x : Config :=
    ⟨fun i k s => (seq (max k s + 1)).2.val.a i k s,
      fun i n p k => (seq (max n k + 1)).2.val.b i n p k,
      fun i n => (seq (n+1)).2.val.c i n⟩
  have limit (j : ℕ) : Agree (seq j).1 x (seq j).2.val := by
    have common (k : ℕ) :
        Agree (seq k).1 (seq (max j k)).2.val (seq k).2.val ∧
        Agree (seq j).1 (seq (max j k)).2.val (seq j).2.val :=
      ⟨chain _ _ (le_max_right _ _), chain _ _ (le_max_left _ _)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i k s hk hs
      let m := max k s + 1
      have hk' : k < (seq m).1 := (Nat.lt_succ_of_le (le_max_left k s)).trans_le (bound m)
      have hs' : s < (seq m).1 := (Nat.lt_succ_of_le (le_max_right k s)).trans_le (bound m)
      exact ((common m).1.1 i k s hk' hs').symm.trans ((common m).2.1 i k s hk hs)
    · intro i n p k hn hk
      let m := max n k + 1
      have hn' : n < (seq m).1 := (Nat.lt_succ_of_le (le_max_left n k)).trans_le (bound m)
      have hk' : k < (seq m).1 := (Nat.lt_succ_of_le (le_max_right n k)).trans_le (bound m)
      exact ((common m).1.2.1 i n p k hn' hk').symm.trans
        ((common m).2.2.1 i n p k hn hk)
    · intro i n hn
      have hn' : n < (seq (n+1)).1 := (Nat.lt_succ_self n).trans_le (bound (n+1))
      exact ((common (n+1)).1.2.2 i n hn').symm.trans ((common (n+1)).2.2.2 i n hn)
  have localSafe (j : ℕ) : Safe (seq j).2.val := (seq j).2.property
  have hx : Safe x := by
    refine ⟨?_, ?_, ?_⟩
    · intro k s t h
      let j := k+s+t+1
      have hk : k < (seq j).1 := (show k < j by dsimp [j]; omega).trans_le (bound j)
      have hs : s < (seq j).1 := (show s < j by dsimp [j]; omega).trans_le (bound j)
      have ht : t < (seq j).1 := (show t < j by dsimp [j]; omega).trans_le (bound j)
      rw [(limit j).1 false k s hk hs] at h
      rw [(limit j).1 true k t hk ht]
      exact (localSafe j).1 k s t h
    · intro i n p k s h
      let j := n+k+s+1
      have hn : n < (seq j).1 := (show n < j by dsimp [j]; omega).trans_le (bound j)
      have hk : k < (seq j).1 := (show k < j by dsimp [j]; omega).trans_le (bound j)
      have hs : s < (seq j).1 := (show s < j by dsimp [j]; omega).trans_le (bound j)
      rw [(limit j).2.1 i n p k hn hk] at h
      rw [(limit j).1 (!i) k s hk hs]
      exact (localSafe j).2.1 i n p k s h
    · intro i n p m q k hp hq
      let j := n+m+k+1
      have hn : n < (seq j).1 := (show n < j by dsimp [j]; omega).trans_le (bound j)
      have hm : m < (seq j).1 := (show m < j by dsimp [j]; omega).trans_le (bound j)
      have hk : k < (seq j).1 := (show k < j by dsimp [j]; omega).trans_le (bound j)
      rw [(limit j).2.1 i n p k hn hk] at hp
      rw [(limit j).2.1 (!i) m q k hm hk] at hq
      rw [(limit j).2.2 i n hn]
      exact (localSafe j).2.2 i n p m q k hp hq
  exact ⟨x, hx, fun j => (step j).2.2 x hx (limit (j+1))⟩

def rawA (x : Config) (j : ℕ) : Bool :=
  ((Encodable.decode (α := Bool × ℕ × ℕ) j).map
    (fun v => x.a v.1 v.2.1 v.2.2)).getD false

def rawB (x : Config) (i : Bool) (j : ℕ) : Bool :=
  ((Encodable.decode (α := ℕ × Bool × ℕ) j).map
    (fun v => x.b i v.1 v.2.1 v.2.2)).getD false

theorem rawA_at (x : Config) (i : Bool) (k s : ℕ) :
    rawA x (Encodable.encode (i,k,s)) = x.a i k s := by
  simp [rawA, Encodable.encodek]

theorem rawB_at (x : Config) (i : Bool) (n : ℕ) (p : Bool) (k : ℕ) :
    rawB x i (Encodable.encode (n,p,k)) = x.b i n p k := by
  simp [rawB, Encodable.encodek]


theorem rawA_local (x : Config) (j : ℕ) :
    ∃ M, ∀ z, Agree M z x → rawA z j = rawA x j := by
  cases h : Encodable.decode (α := Bool × ℕ × ℕ) j with
  | none => exact ⟨0, fun z _ => by simp [rawA, h]⟩
  | some v =>
    obtain ⟨i,k,s⟩ := v
    exact ⟨k+s+1, fun z hz => by simpa [rawA, h] using hz.1 i k s (by omega) (by omega)⟩

theorem rawB_local (x : Config) (i : Bool) (j : ℕ) :
    ∃ M, ∀ z, Agree M z x → rawB z i j = rawB x i j := by
  cases h : Encodable.decode (α := ℕ × Bool × ℕ) j with
  | none => exact ⟨0, fun z _ => by simp [rawB, h]⟩
  | some v =>
    obtain ⟨n,p,k⟩ := v
    exact ⟨n+k+1, fun z hz => by simpa [rawB, h] using hz.2.1 i n p k (by omega) (by omega)⟩

theorem prefix_local (x : Config) (i : Bool) (N : ℕ) :
    ∃ M, ∀ z, Agree M z x →
      initialSegment (oracleJoin (rawB z i) (rawA z)) N =
        initialSegment (oracleJoin (rawB x i) (rawA x)) N := by
  have stable : ∃ M, ∀ z, Agree M z x → ∀ j < N,
      oracleJoin (rawB z i) (rawA z) j = oracleJoin (rawB x i) (rawA x) j := by
    induction N with
    | zero => exact ⟨0, fun z hz j hj => by omega⟩
    | succ N ih =>
      obtain ⟨M,hM⟩ := ih
      obtain ⟨A,hA⟩ := rawA_local x (N / 2)
      obtain ⟨B,hB⟩ := rawB_local x i (N / 2)
      refine ⟨M+A+B, ?_⟩
      intro z hz j hj
      by_cases hjN : j < N
      · exact hM z (agree_mono hz (by omega)) j hjN
      · have : j = N := by omega
        subst j
        simp only [oracleJoin, hA z (agree_mono hz (by omega)),
          hB z (agree_mono hz (by omega))]
  obtain ⟨M,hM⟩ := stable
  exact ⟨M, fun z hz => congrArg List.ofFn (funext fun j => hM z hz j j.isLt)⟩

abbrev TestFun := (ℕ × Bool) × List Bool × ℕ → Bool

def Hit (f : TestFun) (x : Config) (i : Bool) (n : ℕ) (p : Bool) : Prop :=
  ∃ N s, f ((n,p), initialSegment (oracleJoin (rawB x i) (rawA x)) N,s) = true

def Refutes (i : Bool) (f : TestFun) (x : Config) : Prop :=
  ¬ ∀ n p, (x.c i n = p ↔ Hit f x i n p)

theorem refutes_dense (i : Bool) (f : TestFun) : Dense (Refutes i f) := by
  classical
  intro x L hx
  -- Clear the fresh row on cells that might retain marks on the other side.
  let cut : Config := {x with b := fun j n p k =>
    if j = i ∧ n = L ∧ k < L then false else x.b j n p k}
  have cut_sub {j n p k} (h : cut.b j n p k = true) : x.b j n p k = true := by
    by_cases h' : j = i ∧ n = L ∧ k < L
    · simp [cut, h'] at h
    · simpa [cut, h'] using h
  have hcut : Safe cut :=
    ⟨hx.1, fun j n p k s h => hx.2.1 j n p k s (cut_sub h),
      fun j n p m q k h g => hx.2.2 j n p m q k (cut_sub h) (cut_sub g)⟩
  have cut_agree : Agree L cut x := by
    refine ⟨?_,?_,?_⟩
    · intros
      rfl
    · intro j n p k hn hk
      have h : n ≠ L := Nat.ne_of_lt hn
      simp [cut, h]
    · intros
      rfl
  by_cases he : ∃ z, Safe z ∧ Agree (L+1) z cut ∧ ∃ p, Hit f z i L p
  · obtain ⟨z,hz,hzc,p,N,s,h⟩ := he
    -- Keep both oracles used by this test, then change the target bit.
    let y : Config := ⟨z.a,
      fun j n q k => if j = i ∨ (n < L ∧ k < L) then z.b j n q k else false,
      fun j n => if j = i ∧ n = L then !p else z.c j n⟩
    have y_sub {j n q k} (h : y.b j n q k = true) : z.b j n q k = true := by
      by_cases h' : j = i ∨ (n < L ∧ k < L)
      · simpa [y,h'] using h
      · simp [y,h'] at h
    have hy : Safe y := by
      refine ⟨hz.1, fun j n q k t h' => hz.2.1 j n q k t (y_sub h'), ?_⟩
      intro j n q m r k hq hr
      by_cases hf : j = i ∧ n = L
      · obtain ⟨hj,hn⟩ := hf
        subst j
        subst n
        have hne : (!i) ≠ i := by cases i <;> decide
        have hk : k < L := by
          by_contra hn
          simp [y,hne,hn] at hr
        have hz0 : z.b i L q k = false := by
          rw [hzc.2.1 i L q k (by omega) (by omega)]
          simp [cut,hk]
        rw [y_sub hq] at hz0
        contradiction
      · simpa [y,hf] using hz.2.2 j n q m r k (y_sub hq) (y_sub hr)
    have hyz : Agree L y z := by
      refine ⟨?_,?_,?_⟩
      · intros
        rfl
      · intro j n q k hn hk
        simp [y,hn,hk]
      · intro j n hn
        simp [y,Nat.ne_of_lt hn]
    have hraw : rawB y i = rawB z i := by
      funext j
      simp [rawB,y]
    have hit_y : f ((L,p), initialSegment (oracleJoin (rawB y i) (rawA y)) N,s) = true := by
      rw [hraw]
      exact h
    obtain ⟨M,hM⟩ := prefix_local y i N
    refine ⟨y,M+L+1,hy,agree_trans hyz (agree_trans (agree_mono hzc (by omega)) cut_agree),
      by omega,?_⟩
    intro w _ hw hall
    have hh : Hit f w i L p := by
      refine ⟨N,s,?_⟩
      rw [hM w (agree_mono hw (by omega))]
      exact hit_y
    have hc := (hall L p).2 hh
    rw [hw.2.2 i L (by omega)] at hc
    change (if i = i ∧ L = L then !p else z.c i L) = p at hc
    rw [if_pos ⟨rfl,rfl⟩] at hc
    exact (Bool.not_eq_self p).mp hc
  · refine ⟨cut,L+1,hcut,cut_agree,by omega,?_⟩
    intro w hw hwa hall
    exact he ⟨w,hw,hwa,w.c i L,(hall L (w.c i L)).1 rfl⟩

def Respect (i : Bool) (n : ℕ) (p : Bool) (k : ℕ) (x : Config) : Prop :=
  x.b i n p k = true → p ≠ x.c i n → ∃ s, x.a i k s = true

theorem respect_dense (i : Bool) (n : ℕ) (p : Bool) (k : ℕ) :
    Dense (Respect i n p k) := by
  classical
  intro x L hx
  by_cases h : x.b i n p k = true ∧ p ≠ x.c i n
  · have opp (s : ℕ) : x.a (!i) k s = false := hx.2.1 i n p k s h.1
    have noOpp (m : ℕ) (q : Bool) : x.b (!i) m q k = false := by
      cases hb : x.b (!i) m q k
      · rfl
      · exact (h.2 (hx.2.2 i n p m q k h.1 hb)).elim
    -- A new stage can force the cell without changing the existing data.
    let z : Config := {x with a := fun j k' s =>
      if j = i ∧ k' = k ∧ s = L then true else x.a j k' s}
    have hz : Safe z := by
      refine ⟨?_,?_,hx.2.2⟩
      · intro k' s t ha
        by_cases hk : k' = k
        · subst k'
          cases i
          · simpa [z] using opp t
          · have ha' : x.a false k s = true := by simpa [z] using ha
            have hh := opp s
            simp [ha'] at hh
        · have ha' : x.a false k' s = true := by simpa [z,hk] using ha
          simpa [z,hk] using hx.1 k' s t ha'
      · intro j m q k' s hb
        by_cases hc : (!j) = i ∧ k' = k ∧ s = L
        · obtain ⟨hi,hk,hs⟩ := hc
          subst k'
          subst s
          have hj : j = !i := by rw [← hi]; simp
          subst j
          have hh := noOpp m q
          change x.b (!i) m q k = true at hb
          rw [hb] at hh
          contradiction
        · simpa only [z,if_neg hc] using hx.2.1 j m q k' s hb
    refine ⟨z,L+n+k+1,hz,?_,by omega,?_⟩
    · refine ⟨?_,?_,?_⟩
      · intro j k' s hk hs
        simp [z,Nat.ne_of_lt hs]
      · intros
        rfl
      · intros
        rfl
    · intro w hw hwa _ _
      refine ⟨L,?_⟩
      rw [hwa.1 i k L (by omega) (by omega)]
      simp [z]
  · refine ⟨x,L+n+k+1,hx,agree_refl _ _,by omega,?_⟩
    intro w _ hw hb hp
    apply (h ⟨?_,?_⟩).elim
    · rwa [hw.2.1 i n p k (by omega) (by omega)] at hb
    · rwa [hw.2.2 i n (by omega)] at hp

def Share (n m : ℕ) (x : Config) : Prop :=
  ∃ k, x.b false n (x.c false n) k = true ∧ x.b true m (x.c true m) k = true

theorem share_dense (n m : ℕ) : Dense (Share n m) := by
  classical
  intro x L hx
  let row : Bool → ℕ := fun i => if i then m else n
  let z : Config := ⟨fun i k s => if k = L then false else x.a i k s,
    fun i j p k => if k = L then decide (j = row i ∧ p = x.c i j) else x.b i j p k, x.c⟩
  have hz : Safe z := by
    refine ⟨?_,?_,?_⟩
    · intro k s t ha
      by_cases h : k = L
      · simp [z,h] at ha
      · simpa [z,h] using hx.1 k s t (by simpa [z,h] using ha)
    · intro i j p k s hb
      by_cases h : k = L
      · simp [z,h]
      · simpa [z,h] using hx.2.1 i j p k s (by simpa [z,h] using hb)
    · intro i j p j' q k hp hq
      by_cases h : k = L
      · have hp' : j = row i ∧ p = x.c i j := by simpa [z,h] using hp
        exact hp'.2
      · exact hx.2.2 i j p j' q k (by simpa [z,h] using hp) (by simpa [z,h] using hq)
  refine ⟨z,L+n+m+1,hz,?_,by omega,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro i k s hk hs
      simp [z,Nat.ne_of_lt hk]
    · intro i j p k hj hk
      simp [z,Nat.ne_of_lt hk]
    · intros
      rfl
  · intro w _ hw
    refine ⟨L,?_⟩
    rw [hw.2.2 false n (by omega),hw.2.2 true m (by omega)]
    rw [hw.2.1 false n _ L (by omega) (by omega),hw.2.1 true m _ L (by omega) (by omega)]
    simp [z,row]


def readBit (l : List Bool) (k : ℕ) (d : Bool) : Bool := l[k]?.getD d

theorem read_initial (a : ℕ → Bool) (N k : ℕ) (d : Bool) :
    readBit (initialSegment a N) k d = if k < N then a k else d := by
  by_cases h : k < N <;> simp [readBit,initialSegment,h]

theorem primRead {α : Type} [Primcodable α] {l : α → List Bool} {k : α → ℕ}
    {d : α → Bool} (hl : Primrec l) (hk : Primrec k) (hd : Primrec d) :
    Primrec (fun v => readBit (l v) (k v) (d v)) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp hl hk) hd

theorem primAnd : Primrec₂ Bool.and := by
  change Primrec (fun v : Bool × Bool => v.1 && v.2)
  have he : (fun v : Bool × Bool => v.1 && v.2) =
      fun v : Bool × Bool => bif v.1 then v.2 else false := by
    funext v
    cases v.1 <;> rfl
  rw [he]
  exact Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)

theorem primNot : Primrec Bool.not := by
  have he : Bool.not = fun b : Bool => bif b then false else true := by
    funext b
    cases b <;> rfl
  rw [he]
  exact Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)

abbrev BadInput := List Bool × List Bool × ℕ
abbrev AIndex := Bool × ℕ × ℕ

def badBranch (v : BadInput) (u : AIndex) : Bool :=
  readBit v.2.1 v.2.2 false && (readBit v.1 u.2.1 u.1 == !u.1)

def badTest (v : BadInput) : Bool :=
  (Encodable.decode (α := AIndex) v.2.2).casesOn false (badBranch v)

theorem badTest_computable : Computable badTest := by
  apply Primrec.to_comp
  apply Primrec.option_casesOn (Primrec.decode.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const false)
  change Primrec (fun v : BadInput × AIndex => badBranch v.1 v.2)
  have hL : Primrec (fun v : BadInput × AIndex => v.1.1) := Primrec.fst.comp Primrec.fst
  have hO : Primrec (fun v : BadInput × AIndex => v.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hJ : Primrec (fun v : BadInput × AIndex => v.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun v : BadInput × AIndex => v.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun v : BadInput × AIndex => v.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact primAnd.comp (primRead hO hJ (Primrec.const false))
    (Primrec.beq.comp (primRead hL hk hi) (primNot.comp hi))

theorem badTest_spec (x : Config) (l : List Bool) (N J : ℕ) :
    badTest (l,initialSegment (rawA x) N,J) = true ↔
      ∃ i k s, Encodable.decode (α := AIndex) J = some (i,k,s) ∧
        J < N ∧ x.a i k s = true ∧ readBit l k i = !i := by
  cases h : Encodable.decode (α := AIndex) J with
  | none => simp [badTest,h]
  | some v =>
    obtain ⟨i,k,s⟩ := v
    by_cases hN : J < N <;>
      simp [badTest,badBranch,h,read_initial,hN,rawA]

def paths (x : Config) : Set (ℕ → Bool) :=
  {y | ∀ i k s, x.a i k s = true → y k = i}

theorem paths_nonempty (x : Config) (hx : Safe x) : (paths x).Nonempty := by
  classical
  refine ⟨fun k => if ∃ t, x.a true k t = true then true else false, ?_⟩
  intro i k s ha
  cases i
  · have hh : ¬ ∃ t, x.a true k t = true := by
      rintro ⟨t,ht⟩
      have h := hx.1 k s t ha
      rw [h] at ht
      contradiction
    simp [hh]
  · simp [show ∃ t, x.a true k t = true from ⟨s,ha⟩]

theorem paths_relative (x : Config) : Pi01Relative (rawA x) (paths x) := by
  let forbidden (l : List Bool) :=
    ∃ i k s, x.a i k s = true ∧ readBit l k i = !i
  refine ⟨forbidden, ⟨badTest,badTest_computable,?_⟩, ?_⟩
  · intro l
    constructor
    · rintro ⟨i,k,s,ha,hl⟩
      let J := Encodable.encode (i,k,s)
      exact ⟨J+1,J,(badTest_spec x l (J+1) J).2
        ⟨i,k,s,Encodable.encodek _,Nat.lt_succ_self J,ha,hl⟩⟩
    · rintro ⟨N,J,h⟩
      obtain ⟨i,k,s,_,_,ha,hl⟩ := (badTest_spec x l N J).1 h
      exact ⟨i,k,s,ha,hl⟩
  · intro y
    constructor
    · intro hy N
      rintro ⟨i,k,s,ha,hl⟩
      have hk := hy i k s ha
      simp only [read_initial,hk,ite_self] at hl
      cases i <;> contradiction
    · intro hy i k s ha
      by_contra hn
      apply hy (k+1)
      refine ⟨i,k,s,ha,?_⟩
      rw [read_initial,if_pos (Nat.lt_succ_self k)]
      exact Bool.eq_not_of_ne hn

def markTest (i : Bool) (v : (ℕ × Bool) × List Bool × ℕ) : Bool :=
  let k := v.2.2
  readBit v.2.1 (2 * Encodable.encode (v.1.1,v.1.2,k)) false &&
    (readBit v.2.1 (2*k+1) i == !i)

theorem markTest_computable (i : Bool) : Computable (markTest i) := by
  apply Primrec.to_comp
  have hL : Primrec (fun v : (ℕ × Bool) × List Bool × ℕ => v.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun v : (ℕ × Bool) × List Bool × ℕ => v.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun v : (ℕ × Bool) × List Bool × ℕ => v.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun v : (ℕ × Bool) × List Bool × ℕ => v.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hE := Primrec.encode.comp (hn.pair (hp.pair hk))
  have hEven := Primrec.nat_mul.comp (Primrec.const 2) hE
  have hOdd := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const 1)
  exact primAnd.comp (primRead hL hEven (Primrec.const false))
    (Primrec.beq.comp (primRead hL hOdd (Primrec.const i)) (Primrec.const (!i)))

theorem join_even (a b : ℕ → Bool) (j : ℕ) : oracleJoin b a (2*j) = b j := by
  have hm : 2*j % 2 = 0 := by omega
  have hd : 2*j / 2 = j := by omega
  simp [oracleJoin,hm,hd]

theorem join_odd (a b : ℕ → Bool) (j : ℕ) : oracleJoin b a (2*j+1) = a j := by
  have hd : (2*j+1) / 2 = j := by omega
  simp [oracleJoin,hd]

theorem mark_sound (x : Config) (i : Bool) (y : ℕ → Bool) (n : ℕ) (p : Bool) :
    (∃ N k, markTest i ((n,p),initialSegment (oracleJoin (rawB x i) y) N,k) = true) ↔
      ∃ k, x.b i n p k = true ∧ y k = !i := by
  constructor
  · rintro ⟨N,k,h⟩
    have hh : (if 2 * Encodable.encode (n,p,k) < N then x.b i n p k else false) = true ∧
        (if 2*k+1 < N then y k else i) = !i := by
      simpa only [markTest,Bool.and_eq_true,beq_iff_eq,read_initial,join_even,
        join_odd,rawB_at] using h
    refine ⟨k,?_,?_⟩
    · split at hh <;> simp_all
    · by_cases hk : 2*k+1 < N
      · simpa only [if_pos hk] using hh.2
      · have hi : i = !i := by simpa only [if_neg hk] using hh.2
        exact ((Bool.not_eq_self i).1 hi.symm).elim
  · rintro ⟨k,hb,hy⟩
    let N := 2 * Encodable.encode (n,p,k) + (2*k+1) + 1
    have h₁ : 2 * Encodable.encode (n,p,k) < N := by dsimp [N]; omega
    have h₂ : 2*k+1 < N := by dsimp [N]; omega
    exact ⟨N,k,by
      simp only [markTest,read_initial,if_pos h₁,if_pos h₂,join_even,join_odd,
        rawB_at,hb,hy,Bool.and_self,beq_self_eq_true]⟩

def Outcome (x : Config) (y : ℕ → Bool) (i : Bool) (n : ℕ) : Prop :=
  ∃ k, x.b i n (x.c i n) k = true ∧ y k = !i

theorem total_reduces (x : Config) (y : ℕ → Bool) (i : Bool) (hy : y ∈ paths x)
    (hr : ∀ n p k, Respect i n p k x) (ht : ∀ n, Outcome x y i n) :
    TuringReducible (x.c i) (oracleJoin (rawB x i) y) := by
  refine ⟨markTest i, markTest_computable i, ?_⟩
  rintro ⟨n,p⟩
  change x.c i n = p ↔ ∃ N k, markTest i ((n,p),initialSegment (oracleJoin (rawB x i) y) N,k) = true
  rw [mark_sound]
  constructor
  · rintro rfl
    exact ht n
  · rintro ⟨k,hb,hk⟩
    by_contra hn
    obtain ⟨s,hs⟩ := hr n p k hb (Ne.symm hn)
    have h := hy i k s hs
    rw [h] at hk
    exact (Bool.not_eq_self i).1 hk.symm

theorem either_total (x : Config) (y : ℕ → Bool) (hs : ∀ n m, Share n m x) :
    (∀ n, Outcome x y false n) ∨ ∀ m, Outcome x y true m := by
  classical
  by_cases h : ∀ n, Outcome x y false n
  · exact Or.inl h
  · obtain ⟨n,hn⟩ := not_forall.mp h
    right
    intro m
    obtain ⟨k,hb,hc⟩ := hs n m
    cases hy : y k
    · exact ⟨k,hc,hy⟩
    · exact (hn ⟨k,hb,hy⟩).elim


abbrev TestInput := (ℕ × Bool) × List Bool × ℕ
abbrev EffectiveTest := {f : TestFun // Computable f}

def numericalTest (f : TestFun) (k : ℕ) : Part ℕ :=
  (↑(Encodable.decode (α := TestInput) k) : Part TestInput).bind
    (fun v => Part.map Encodable.encode (Part.some (f v)))

theorem numerical_at (f : TestFun) (v : TestInput) :
    numericalTest f (Encodable.encode v) = Part.some (Encodable.encode (f v)) := by
  simp [numericalTest,Encodable.encodek]

noncomputable def testCode (f : EffectiveTest) : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp
    (show Nat.Partrec (numericalTest f.val) from f.property))

theorem testCode_eval (f : EffectiveTest) : (testCode f).eval = numericalTest f.val :=
  Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
    (show Nat.Partrec (numericalTest f.val) from f.property))

theorem test_countable : Countable EffectiveTest := by
  refine Function.Injective.countable (f := testCode) ?_
  intro f g h
  apply Subtype.ext
  funext v
  have he : numericalTest f.val (Encodable.encode v) =
      numericalTest g.val (Encodable.encode v) := by
    rw [←testCode_eval f,←testCode_eval g,h]
  rw [numerical_at,numerical_at] at he
  exact Encodable.encode_injective (Part.some_inj.mp he)

theorem fusion_encodable {D : Type} [Encodable D] (P : D → Config → Prop)
    (hP : ∀ d, Dense (P d)) : ∃ x, Safe x ∧ ∀ d, P d x := by
  let R (j : ℕ) (x : Config) : Prop :=
    match Encodable.decode (α := D) j with
    | none => True
    | some d => P d x
  have hR (j : ℕ) : Dense (R j) := by
    cases h : Encodable.decode (α := D) j with
    | none =>
      intro x L hx
      exact ⟨x,L+1,hx,agree_refl _ _,by omega,fun _ _ _ => by simp [R,h]⟩
    | some d => simpa [R,h] using hP d
  obtain ⟨x,hx,h⟩ := fusion R hR
  exact ⟨x,hx,fun d => by simpa [R,Encodable.encodek] using h (Encodable.encode d)⟩

abbrev Demand := (Bool × ℕ × Bool × ℕ) ⊕ ((ℕ × ℕ) ⊕ (Bool × EffectiveTest))

def respond (d : Demand) : Config → Prop :=
  match d with
  | Sum.inl (i,n,p,k) => Respect i n p k
  | Sum.inr (Sum.inl (n,m)) => Share n m
  | Sum.inr (Sum.inr (i,f)) => Refutes i f.val

theorem respond_dense (d : Demand) : Dense (respond d) := by
  rcases d with ⟨i,n,p,k⟩ | (⟨n,m⟩ | ⟨i,f⟩)
  · exact respect_dense i n p k
  · exact share_dense n m
  · exact refutes_dense i f.val

theorem configured :
    ∃ x, Safe x ∧ (∀ i n p k, Respect i n p k x) ∧ (∀ n m, Share n m x) ∧
      ∀ i, ¬ TuringReducible (x.c i) (oracleJoin (rawB x i) (rawA x)) := by
  let : Countable EffectiveTest := test_countable
  let : Encodable EffectiveTest := Encodable.ofCountable EffectiveTest
  obtain ⟨x,hx,h⟩ := fusion_encodable respond respond_dense
  refine ⟨x,hx,fun i n p k => h (Sum.inl (i,n,p,k)),
    fun n m => h (Sum.inr (Sum.inl (n,m))),?_⟩
  intro i ht
  obtain ⟨f,hf,hall⟩ := ht
  apply h (Sum.inr (Sum.inr (i,⟨f,hf⟩)))
  intro n p
  exact hall (n,p)

end ConeGrid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482264.main) := by
  intro h
  obtain ⟨x,hx,hr,hs,hn⟩ := ConeGrid.configured
  obtain ⟨y,hy,h₀,h₁⟩ :=
    h (ConeGrid.paths x) (ConeGrid.rawA x) (x.c false) (ConeGrid.rawB x false)
      (x.c true) (ConeGrid.rawB x true) (ConeGrid.paths_nonempty x hx)
      (ConeGrid.paths_relative x) (hn false) (hn true)
  rcases ConeGrid.either_total x y hs with hf | ht
  · exact h₀ (ConeGrid.total_reduces x y false hy (hr false) hf)
  · exact h₁ (ConeGrid.total_reduces x y true hy (hr true) ht)
