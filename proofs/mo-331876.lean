import OMAStatements.S_mo_331876
import Mathlib

-- Problem: mo-331876
-- Upstream: https://mathoverflow.net/questions/331876
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_331876
open OMA.S_mo_331876
variable {F : FieldData} {n a b : Nat}

lemma mz (F : FieldData) (x : F.Carrier) : F.mul x F.zero = F.zero := by
  let y := F.mul x F.zero
  have h : y = F.add y y := by
    unfold y
    rw [← F.left_distrib, F.zero_add]
  calc
    y = F.add F.zero y := (F.zero_add _).symm
    _ = F.add (F.add y (F.neg y)) y := by rw [F.add_neg]
    _ = F.add (F.add y y) (F.neg y) := by
      rw [F.add_assoc, F.add_comm (F.neg y), ← F.add_assoc]
    _ = F.zero := by rw [← h, F.add_neg]

def unitV (F : FieldData) (i : Fin n) : Fin n → F.Carrier :=
  fun j => if i = j then F.one else F.zero

lemma comb {k : Nat} (e : Fin k → Fin n) (he : Function.Injective e)
    (c : Fin k → F.Carrier) (j : Fin n) :
    (∀ i, e i = j → finLinComb F c (unitV F ∘ e) j = c i) ∧
    ((∀ i, e i ≠ j) → finLinComb F c (unitV F ∘ e) j = F.zero) := by
  induction k with
  | zero => exact ⟨fun i => Fin.elim0 i, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨h,g⟩ := ih (e ∘ Fin.castSucc) (he.comp (Fin.castSucc_injective _))
      (fun i => c i.castSucc)
    simp only [finLinComb, vecAdd, vecSmul, Function.comp_def] at h g ⊢
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun t => ?_) i <;> intro hj <;> subst j
      · rw [g (fun t ht => Fin.castSucc_ne_last t (he ht))]
        simp [unitV, Fin.last, F.zero_add, F.mul_comm _ F.one, F.one_mul]
      · rw [h t rfl]
        have hn : e (Fin.last k) ≠ e t.castSucc := fun ht =>
          Fin.castSucc_ne_last t (he ht.symm)
        simp [unitV, Fin.last] at hn ⊢
        rw [if_neg hn, mz, F.add_comm, F.zero_add]
    · intro hj
      rw [g (fun t => hj _)]
      simp [unitV, hj, mz, F.zero_add]

def supp (F : FieldData) (n : Nat) (P : Nat → Prop) : Subspace F n where
  mem v := ∀ j, ¬ P j.val → v j = F.zero
  zero_mem _ _ := rfl
  add_mem := by
    intro u v hu hv j hj
    simp [vecAdd, hu j hj, hv j hj, F.zero_add]
  smul_mem := by
    intro c v hv j hj
    simp [vecSmul, hv j hj, mz]

lemma basis (P : Nat → Prop) {k : Nat} (e : Fin k → Fin n)
    (he : Function.Injective e) (hp : ∀ j : Fin n, P j.val ↔ ∃ i, e i = j) :
    ∃ B : Fin k → (Fin n → F.Carrier),
      (∀ c, finLinComb F c B = vecZero F n → ∀ i, c i = F.zero) ∧
      (∀ v, (supp F n P).mem v ↔ ∃ c, finLinComb F c B = v) := by
  refine ⟨unitV F ∘ e, ?_, ?_⟩
  · intro c hc i
    exact ((comb e he c (e i)).1 i rfl).symm.trans (congrFun hc _)
  · intro v
    constructor
    · intro hv
      refine ⟨v ∘ e, ?_⟩
      funext j
      by_cases hj : P j.val
      · obtain ⟨i,rfl⟩ := (hp j).mp hj
        exact (comb e he _ _).1 i rfl
      · rw [hv j hj]
        exact (comb e he _ _).2 fun i h => hj ((hp j).mpr ⟨i,h⟩)
    · rintro ⟨c,rfl⟩ j hj
      exact (comb e he _ _).2 fun i h => hj ((hp j).mpr ⟨i,h⟩)

def rect (F : FieldData) (k : Nat) : CompleteSpringerFlag F (twoRowN F k) where
  space m := supp F _ (· < m.val)
  bot v h := funext fun j => h j (by simp only at *; omega)
  top v j hj := (hj j.isLt).elim
  mono m hm v h j hj := h j (by simp only at *; omega)
  n_stable := by
    intro m hm v h j hj
    simp only at hj
    unfold twoRowN
    split
    · apply h
      simp only
      omega
    · rfl
  has_basis := by
    intro m hm
    apply basis _ (Fin.castLE hm) (Fin.castLE_injective hm)
    intro j
    exact ⟨fun h => ⟨⟨j.val,h⟩,rfl⟩, by rintro ⟨i,rfl⟩; exact i.isLt⟩

lemma rectIter {k : Nat} (v : Fin (2*k) → F.Carrier) (m : Nat)
    (h : ∀ j : Fin (2*k), m ≤ j.val → v j = F.zero) (r : Nat) (j : Fin (2*k))
    (hj : m ≤ j.val + 2*r) : iterN (twoRowN F k) r v j = F.zero := by
  induction r generalizing j with
  | zero => exact h j (by omega)
  | succ r ih =>
    rw [iterN, twoRowN]
    split
    · apply ih
      simp only
      omega
    · rfl

lemma shift (v : Fin (a+b) → F.Carrier) (r : Nat) (hr : 0 < r)
    (j : Fin (a+b)) :
    iterN (hookN F a b) r v j =
      if h : j.val + r < a then v ⟨j.val+r, by omega⟩ else F.zero := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [iterN, hookN]
    by_cases hz : r = 0
    · subst r
      simp [iterN]
    split
    · rw [ih (by omega)]
      simp only
      split <;> split
      · congr 1
        ext
        simp
        omega
      all_goals first | rfl | omega
    · rw [dif_neg (by omega)]

def row (T : HookSYT a b) (m : Nat) :=
  if h : m ≤ a+b then T.rowCount ⟨m,by omega⟩ else a

lemma re (T : HookSYT a b) {m : Nat} (h : m ≤ a+b) :
    row T m = T.rowCount ⟨m,by omega⟩ := dif_pos h

lemma step (T : HookSYT a b) {m : Nat} (h : m < a+b) :
    row T (m+1) = row T m ∨ row T (m+1) = row T m + 1 := by
  rw [re T h, re T (by omega : m ≤ a+b)]
  exact T.step m h

lemma bounds (T : HookSYT a b) {m : Nat} (h : m ≤ a+b) :
    row T m ≤ m ∧ m ≤ row T m + b ∧ row T m ≤ a := by
  have up : ∀ i j, i ≤ j → j ≤ a+b → row T i ≤ row T j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | @step j _ ih =>
      intro hj
      change row T i ≤ row T (j+1)
      have := step T (show j < a+b from hj)
      specialize ih (by omega)
      omega
  have ht := up m (a+b) h le_rfl
  rw [re T le_rfl, T.top_val] at ht
  refine ⟨?_, by rw [re T h]; exact T.col_bound m h, ht⟩
  clear ht
  induction m with
  | zero => rw [re T h,T.zero_val]
  | succ m ih =>
    specialize ih (by omega)
    have := step T (show m < a+b from h)
    omega

lemma lastB (T : HookSYT a b) : a ≤ hookLastRow T ∧ hookLastRow T ≤ a+b := by
  suffices ∀ m, m ≤ a+b → row T m = a →
      a ≤ hookLastRowAux T m ∧ hookLastRowAux T m ≤ m by
    apply this _ le_rfl
    rw [re T le_rfl,T.top_val]
  intro m
  induction m with
  | zero =>
    intro h hm
    rw [re T h,T.zero_val] at hm
    simp [hookLastRowAux, ← hm]
  | succ m ih =>
    intro h hm
    rw [hookLastRowAux,dif_pos h]
    split
    · rename_i he
      obtain ⟨u,v⟩ := ih (by omega) ((re T (by omega)).trans he)
      omega
    · have := bounds T h
      omega

def p (T U : HookSYT a b) (m : Nat) := min (row T m) (row U m)

def region (a m x j : Nat) := j < x ∨ (a ≤ j ∧ j+x < a+m)

lemma pb (T U : HookSYT a b) {m : Nat} (h : m ≤ a+b) :
    p T U m ≤ m ∧ m ≤ p T U m + b ∧ p T U m ≤ a := by
  have := bounds T h
  have := bounds U h
  unfold p
  omega

lemma regBasis (F : FieldData) {m x : Nat} (hx : x ≤ m) (hb : m ≤ x+b) (ha : x ≤ a) :
    ∃ B : Fin m → (Fin (a+b) → F.Carrier),
      (∀ c, finLinComb F c B = vecZero F (a+b) → ∀ i, c i = F.zero) ∧
      (∀ v, (supp F (a+b) (region a m x)).mem v ↔ ∃ c, finLinComb F c B = v) := by
  let e : Fin m → Fin (a+b) := fun i =>
    ⟨if i.val < x then i.val else a+i.val-x, by split <;> omega⟩
  apply basis _ e
  · intro i j hij
    have := congrArg Fin.val hij
    simp only [e] at this
    apply Fin.ext
    split_ifs at this <;> omega
  · intro j
    unfold region
    constructor
    · rintro (h|h)
      · exact ⟨⟨j.val,by omega⟩, Fin.ext (if_pos h)⟩
      · refine ⟨⟨j.val+x-a,by omega⟩, Fin.ext ?_⟩
        simp only [e]
        split <;> omega
    · rintro ⟨i,rfl⟩
      simp only [e]
      split <;> omega

lemma ps (T U : HookSYT a b) {m : Nat} (h : m < a+b) :
    p T U m ≤ p T U (m+1) ∧ p T U (m+1) ≤ p T U m + 1 := by
  have := step T h
  have := step U h
  unfold p
  omega

def hookFlag (F : FieldData) (T U : HookSYT a b) :
    CompleteSpringerFlag F (hookN F a b) where
  space m := supp F _ (region a m.val (p T U m.val))
  bot := by
    intro v h
    funext j
    apply h
    have := pb T U (Nat.zero_le (a+b))
    simp only [region]
    omega
  top := by
    intro v j hj
    have := pb T U (le_refl (a+b))
    simp only [region] at hj
    omega
  mono := by
    intro m hm v h j hj
    apply h
    have := ps T U hm
    simp only [region] at hj ⊢
    omega
  n_stable := by
    intro m hm v h j hj
    unfold hookN
    split
    · apply h
      have := ps T U hm
      simp only [region] at hj ⊢
      omega
    · rfl
  has_basis := by
    intro m hm
    obtain ⟨x,y,z⟩ := pb T U hm
    exact regBasis F x y z

lemma downward {N : (Fin n → F.Carrier) → Fin n → F.Carrier}
    (fl : CompleteSpringerFlag F N) {m : Nat} (hm : m ≤ n) {v}
    (hv : (fl.space ⟨m,by omega⟩).mem v) (r : Nat) (hr : r ≤ m) :
    (fl.space ⟨m-r,by omega⟩).mem (iterN N r v) := by
  induction r with
  | zero => exact hv
  | succ r ih =>
    have h := ih (by omega)
    rw [iterN]
    apply fl.n_stable (m-(r+1)) (by omega)
    convert h using 2
    exact Fin.ext (by simp only; omega)

lemma upward {N : (Fin n → F.Carrier) → Fin n → F.Carrier}
    (fl : CompleteSpringerFlag F N) {m l : Nat} (hl : l ≤ n) (h : m ≤ l) {v}
    (hv : (fl.space ⟨m,by omega⟩).mem v) :
    (fl.space ⟨l,by omega⟩).mem v := by
  induction h with
  | refl => exact hv
  | @step i _ ih => exact fl.mono i hl v (ih (by omega) hv)

lemma spanPrefix (S : Subspace F n) (d : Nat)
    (piv : ∀ i : Fin n, i.val < d → ∃ u, S.mem u ∧ u i ≠ F.zero ∧
      ∀ j : Fin n, i.val < j.val → u j = F.zero)
    (w : Fin n → F.Carrier) (hw : ∀ j : Fin n, d ≤ j.val → w j = F.zero) :
    S.mem w := by
  induction d generalizing w with
  | zero =>
    have : w = vecZero F n := funext fun j => hw j (Nat.zero_le _)
    rw [this]
    exact S.zero_mem
  | succ d ih =>
    specialize ih (fun i hi => piv i (by omega))
    by_cases hd : d < n
    · let i : Fin n := ⟨d,hd⟩
      obtain ⟨u,hu,hn,hz⟩ := piv i (by simp [i])
      let c := F.mul (w i) (F.inv (u i))
      let z := vecSmul F c u
      have hm := S.smul_mem c hu
      have hzi : z i = w i := by
        change F.mul (F.mul _ _) _ = _
        rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ hn, F.mul_comm, F.one_mul]
      have hneg (x : F.Carrier) : F.mul (F.neg F.one) x = F.neg x := by
        have h : F.add x (F.mul (F.neg F.one) x) = F.zero := by
          rw [F.mul_comm (F.neg _), ← mz F x, ← F.add_neg F.one, F.left_distrib,
            F.mul_comm x F.one, F.one_mul]
        calc
          _ = F.add F.zero _ := (F.zero_add _).symm
          _ = F.neg x := by
            rw [← F.add_neg x, F.add_comm x (F.neg x), F.add_assoc, h, F.add_comm, F.zero_add]
      let y := vecAdd F w (vecSmul F (F.neg F.one) z)
      have hy : S.mem y := by
        apply ih
        intro j hj
        change F.add (w j) (F.mul _ (z j)) = _
        by_cases he : j = i
        · subst j
          rw [hneg, hzi, F.add_neg]
        · have hj' : d < j.val := by
            by_contra! h
            exact he (Fin.ext (by simp only [i]; omega))
          simp [z, vecSmul, hz j hj', mz, hw j hj', F.zero_add]
      have he : vecAdd F y z = w := by
        funext j
        change F.add (F.add (w j) (F.mul _ (z j))) (z j) = _
        rw [hneg, F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.add_comm, F.zero_add]
      rw [← he]
      exact S.add_mem hy hm
    · exact ih w fun j hj => by omega

lemma faithful (T : HookSYT a b) (fl : CompleteSpringerFlag F (hookN F a b))
    (h : InHookStratum T fl) : InHookComponent T fl := by
  refine ⟨h.1, ?_⟩
  obtain ⟨hl,v,hv,hn⟩ := h.2
  rintro r hr hra hs w ⟨u,rfl⟩
  have ha := (lastB T).1
  apply spanPrefix _ (a-r)
  · intro i hi
    let s := a-1-i.val
    have hsr : r ≤ s := by unfold s; omega
    have hsa : s ≤ a := by unfold s; omega
    refine ⟨iterN (hookN F a b) s v, upward fl hs (by omega : hookLastRow T-s ≤ hookLastRow T-r)
      (downward fl hl hv s (by omega)), ?_, ?_⟩
    · rw [shift v s (by omega), dif_pos (by unfold s; omega)]
      intro he
      apply hn
      funext j
      rw [shift v (a-1) (by omega)]
      split
      · convert he using 2 <;> try rfl
        apply Fin.ext
        simp only [s]
        omega
      · rfl
    · intro j hj
      rw [shift v s (by omega), dif_neg (by unfold s; omega)]
  · intro j hj
    rw [shift u r hr, dif_neg (by omega)]

lemma necessary (T U : HookSYT a b) (fl : CompleteSpringerFlag F (hookN F a b))
    (ht : InHookComponent T fl) (hu : InHookComponent U fl) :
    HookInterCrit T U := by
  intro r hr hra L hl
  let v : Fin (a+b) → F.Carrier := fun _ => F.one
  let w := iterN (hookN F a b) r v
  have hw : (fl.space ⟨L-r,by omega⟩).mem w := by
    unfold L
    rcases le_total (hookLastRow T) (hookLastRow U) with h|h
    · simp only [min_eq_left h] at *
      exact ht.2 r hr hra (by have := lastB T; have := lastB U; omega) w ⟨v,rfl⟩
    · simp only [min_eq_right h] at *
      exact hu.2 r hr hra (by have := lastB T; have := lastB U; omega) w ⟨v,rfl⟩
  have lower (x : Nat) (hx : InKer (hookN F a b) x w) : a ≤ r+x := by
    by_contra! h
    let j : Fin (a+b) := ⟨0,by omega⟩
    have he := congrFun hx j
    change iterN (hookN F a b) x w j = F.zero at he
    apply F.zero_ne_one
    symm
    by_cases hz : x = 0
    · subst x
      rw [iterN] at he
      unfold w at he
      rw [shift v r hr, dif_pos (by simp only [j]; omega)] at he
      exact he
    · rw [shift w x (by omega), dif_pos (by simp only [j]; omega)] at he
      unfold w at he
      rw [shift v r hr, dif_pos (by simp only [j]; omega)] at he
      exact he
  have := lower _ (ht.1 _ hl w hw)
  have := lower _ (hu.1 _ hl w hw)
  omega

lemma kerPart (ha : 1 ≤ a) (T U V : HookSYT a b) (hp : ∀ m, p T U m ≤ row V m)
    (m : Nat) (hm : m ≤ a+b) (v : Fin (a+b) → F.Carrier)
    (hv : ((hookFlag F T U).space ⟨m,by omega⟩).mem v) :
    InKer (hookN F a b) (V.rowCount ⟨m,by omega⟩) v := by
  rw [← re V hm]
  specialize hp m
  have h := pb T U hm
  funext j
  by_cases hz : row V m = 0
  · rw [hz, iterN]
    apply hv
    simp only [region]
    have hzero : m = 0 := by
      by_contra! hn
      have hh := V.first_in_row (by omega)
      have hh' : row V 1 = 1 := (re V (by omega)).trans hh
      have aux : ∀ l, 1 ≤ l → l ≤ a+b → 1 ≤ row V l := by
        intro l hl
        induction hl with
        | refl => intro; omega
        | @step i _ ih =>
          intro hi
          change 1 ≤ row V (i+1)
          have := step V (show i < a+b from hi)
          specialize ih (by omega)
          omega
      have := aux m (by omega) hm
      omega
    omega
  · rw [shift v _ (by omega)]
    split
    · apply hv
      simp only [region]
      omega
    · rfl

lemma criterion (F : FieldData) (ha : 1 ≤ a) (T U : HookSYT a b) :
    (∃ fl : CompleteSpringerFlag F (hookN F a b),
        InHookComponent T fl ∧ InHookComponent U fl) ↔ HookInterCrit T U := by
  constructor
  · rintro ⟨fl,h,g⟩
    exact necessary T U fl h g
  intro hc
  let L := min (hookLastRow T) (hookLastRow U)
  have im (l : Nat) (hl : L ≤ l) (r : Nat) (hr : 1 ≤ r) (hra : r < a)
      (hs : l-r ≤ a+b) (w : Fin (a+b) → F.Carrier) (hw : InIm (hookN F a b) r w) :
      ((hookFlag F T U).space ⟨l-r,by omega⟩).mem w := by
    have hm : L-r ≤ a+b := by omega
    have h : a ≤ r + p T U (L-r) := by
      rw [p, re T hm, re U hm]
      exact hc r hr hra hm
    apply upward (hookFlag F T U) hs (by omega : L-r ≤ l-r)
    obtain ⟨v,rfl⟩ := hw
    intro j hj
    simp only [region] at hj
    rw [shift v r hr, dif_neg (by omega)]
  exact ⟨hookFlag F T U,
    ⟨kerPart ha T U T (fun _ => min_le_left _ _), im _ (min_le_left _ _)⟩,
    ⟨kerPart ha T U U (fun _ => min_le_right _ _), im _ (min_le_right _ _)⟩⟩

def tab (d : Nat) (hd : 2 ≤ d) (hd' : d ≤ 4) : HookSYT 3 1 where
  rowCount m := if m.val < d then m.val else m.val-1
  zero_val := by simp
  top_val := by simp only; split <;> omega
  first_in_row := by intro; simp only; split <;> omega
  step := by intro m hm; simp only; split_ifs <;> omega
  col_bound := by intro m hm; simp only; split <;> omega

end OMA.Aux_mo_331876

open OMA.S_mo_331876 OMA.Aux_mo_331876

theorem OMA.solution : type_of% @OMA.S_mo_331876.main := by
  refine ⟨fun _ _ _ _ => faithful, fun F _ _ => criterion F, ?_, ?_⟩
  · refine ⟨tab 4 (by decide) (by decide), tab 3 (by decide) (by decide),
      tab 2 (by decide) (by decide), ?_⟩
    intro F
    simp only [criterion F (by decide : 1 ≤ 3)]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr hr' L h
      interval_cases r <;> exact Nat.le_refl 3
    · intro r hr hr' L h
      interval_cases r <;> exact Nat.le_refl 3
    · intro h
      have hh := h 1 (by decide) (by decide) (by decide)
      exact (by decide : ¬ 3 ≤ 1 + min 2 1) hh
  · intro F k
    refine ⟨rect F k, ?_⟩
    intro cups c _ v hv j hj
    apply rectIter v (c.right+1) (fun i hi => hv i (not_lt.mpr hi))
    have := c.odd_diff
    have := c.lt_lr
    simp only at hj
    omega
