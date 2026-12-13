import OMAStatements.S_oeis_a356080
import Mathlib

/-!
# Indefinite continuation of the staged Recamán sequence

Conjecture of Peter Munn, OEIS A356080. Proof by @samyycX.
From a record, grow the next step and adjust the record modulo 27.
A repeated ten-step word then reaches any missing target and escapes to a new record.
-/

namespace OMA.RecamanStages

open OMA.S_oeis_a356080

/-- A legal continuation whose final value exceeds every earlier value. -/
def HasRecordExtension (path : List ℕ) : Prop :=
  ∃ (lookahead : List ℕ) (record : ℕ), lookahead.getLast? = some record ∧
    ValidPath (path ++ lookahead) ∧
    ∀ v ∈ path ++ lookahead.dropLast, v < record

private theorem exists_missing (path : List ℕ) : ∃ m : ℕ, m ∉ path := by
  have bound : ∀ l : List ℕ, ∀ v ∈ l, v ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro v hv
      simp only [List.mem_cons] at hv
      rw [List.sum_cons]
      rcases hv with rfl | hv
      · omega
      · have := ih v hv
        omega
  exact ⟨path.sum + 1, fun h => by have := bound _ _ h; omega⟩

/-- Every nonempty family of suitable routes has a shortest, lexicographically
first member. -/
private theorem choose_route (path : List ℕ) (m : ℕ)
    (h : ∃ r, Suitable path m r) :
    ∃ r, Suitable path m r ∧ ∀ s, Suitable path m s → ShortlexLE r s := by
  obtain ⟨r, hr, hmin⟩ := (List.Shortlex.wf Nat.lt_wfRel.wf).has_min
    {r : List ℕ | Suitable path m r} h
  refine ⟨r, hr, ?_⟩
  intro s hs
  rcases trichotomous_of (List.Shortlex (· < ·)) r s with hlt | rfl | hlt
  · rcases List.shortlex_def.mp hlt with hlen | ⟨hlen, hlex⟩
    · exact Or.inl hlen
    · exact Or.inr ⟨hlen, Or.inr hlex⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact (hmin s hs hlt).elim

/-- A one-stage extension theorem implies that the canonical stages exist at
all indices. The chosen route itself supplies the record continuation needed
to apply the theorem again. -/
theorem stages_of_extension
    (extend : ∀ path : List ℕ, ValidPath path → HasRecordExtension path →
      ∀ m : ℕ, m ∉ path → ∃ route, Suitable path m route) :
    ∃ stages : ℕ → List ℕ, stages 0 = [0] ∧
      ∀ n : ℕ, ∃ (missing : ℕ) (route : List ℕ),
        IsLeast {m : ℕ | m ∉ stages n} missing ∧
        Suitable (stages n) missing route ∧
        (∀ other : List ℕ, Suitable (stages n) missing other → ShortlexLE route other) ∧
        stages (n + 1) = stages n ++ route := by
  classical
  let State := {path : List ℕ // ValidPath path ∧ HasRecordExtension path}
  have hzero : ValidPath [0] := by
    refine ⟨rfl, by simp, ?_⟩
    simp
  have hone : ValidPath [0, 1] := by
    refine ⟨rfl, by simp, ?_⟩
    intro i hi
    have : i = 0 := by change i + 1 < 2 at hi; omega
    subst i
    decide
  let initial : State := ⟨[0], hzero, [1], 1, rfl, hone, by simp⟩
  have step (s : State) : ∃ t : State, ∃ (m : ℕ) (r : List ℕ),
      IsLeast {k : ℕ | k ∉ s.val} m ∧ Suitable s.val m r ∧
      (∀ other, Suitable s.val m other → ShortlexLE r other) ∧ t.val = s.val ++ r := by
    let m := Nat.find (exists_missing s.val)
    have hm : m ∉ s.val := Nat.find_spec (exists_missing s.val)
    obtain ⟨r, hr, hrmin⟩ := choose_route s.val m (extend _ s.property.1 s.property.2 m hm)
    exact ⟨⟨s.val ++ r, hr.2.1, hr.2.2⟩, m, r,
      ⟨hm, fun _ h => Nat.find_min' (exists_missing s.val) h⟩, hr, hrmin, rfl⟩
  let stage : ℕ → State := Nat.rec initial (fun _ s => (step s).choose)
  exact ⟨fun n => (stage n).val, rfl, fun n => (step (stage n)).choose_spec⟩

end OMA.RecamanStages

namespace OMA.RecamanStages

open OMA.S_oeis_a356080

theorem strict_dropLast {l : List ℕ} {z : ℕ} (hn : l.Nodup)
    (hl : l.getLast? = some z) (hb : ∀ v ∈ l, v ≤ z) :
    ∀ v ∈ l.dropLast, v < z := by
  obtain ⟨prefixList, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rw [List.dropLast_concat]
  intro v hv
  exact lt_of_le_of_ne (hb v (List.mem_append_left _ hv))
    ((List.nodup_append.mp hn).2.2 v hv z (by simp))

theorem append_trajectory {path : List ℕ} {x N : ℕ} {f : ℕ → ℕ}
    (hpath : ValidPath path) (hlast : path.getLast? = some x) (hN : 0 < N)
    (hfirst : Nat.dist x (f 0) = path.length)
    (hstep : ∀ i, i + 1 < N → Nat.dist (f i) (f (i + 1)) = path.length + i + 1)
    (hinj : ∀ i j, i < N → j < N → f i = f j → i = j)
    (hfresh : ∀ i, i < N → f i ∉ path) :
    ValidPath (path ++ List.ofFn (fun i : Fin N => f i.val)) ∧
      (path ++ List.ofFn (fun i : Fin N => f i.val)).getLast? = some (f (N - 1)) := by
  let route := List.ofFn (fun i : Fin N => f i.val)
  have hlen : route.length = N := List.length_ofFn
  have oldLen : 0 < path.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    simp at hlast
  have getRight {i : ℕ} (lo : path.length ≤ i) (hi : i < path.length + N) :
      (path ++ route).getD i 0 = f (i - path.length) := by
    have hi' : i < (path ++ route).length := by simpa [hlen] using hi
    rw [List.getD_eq_getElem _ _ hi', List.getElem_append_right lo, List.getElem_ofFn]
  have oldLast : path.getD (path.length - 1) 0 = x := by
    simp [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]
  constructor
  · refine ⟨by simp [List.head?_append, hpath.1], List.nodup_append.mpr ⟨hpath.2.1, ?_, ?_⟩, ?_⟩
    · apply List.nodup_ofFn.mpr
      intro i j hij
      exact Fin.ext (hinj i j i.isLt j.isLt hij)
    · intro a ha b hb hab
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact hfresh i i.isLt (hab ▸ ha)
    · intro i hi
      change Nat.dist ((path ++ route).getD i 0) ((path ++ route).getD (i+1) 0) = i+1
      have bound : i+1 < path.length + N := by simpa [route] using hi
      by_cases hold : i + 1 < path.length
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hold]
        exact hpath.2.2 i hold
      by_cases hcross : i < path.length
      · have heq : i+1 = path.length := by omega
        rw [List.getD_append _ _ _ _ hcross, getRight (by omega) bound,
          show i = path.length - 1 by omega, oldLast]
        have hd : path.length - 1 + 1 = path.length := by omega
        simpa [hd] using hfirst
      · rw [getRight (by omega) (by omega), getRight (by omega) bound,
          show i + 1 - path.length = i - path.length + 1 by omega]
        have h := hstep (i - path.length) (by omega)
        simpa [show path.length + (i-path.length) = i by omega] using h
  · change (path ++ route).getLast? = _
    have nonempty := List.length_pos_iff.mp (show 0 < route.length by omega)
    rw [List.getLast?_append_of_ne_nil _ nonempty, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), List.getElem_ofFn]
    simp [route]

private theorem valid_prefix {a b : List ℕ} (hne : a ≠ []) (h : ValidPath (a ++ b)) :
    ValidPath a := by
  refine ⟨?_, (List.nodup_append.mp h.2.1).1, ?_⟩
  · simpa [List.head?_append_of_ne_nil _ hne] using h.1
  · intro i hi
    have hp := h.2.2 i (by simp; omega)
    rwa [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hi] at hp

/-- Cut a legal trajectory at its visit to the target. Its last part remains
the strictly record-setting lookahead required by the stage rule. -/
theorem suitable_of_visit_record {path tail : List ℕ} {m z : ℕ}
    (hm : m ∈ tail) (hlast : tail.getLast? = some z) (hmz : m < z)
    (hvalid : ValidPath (path ++ tail))
    (hrecord : ∀ v ∈ (path ++ tail).dropLast, v < z) :
    ∃ route, Suitable path m route := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  have hb : b ≠ [] := by
    rintro rfl
    simp at hlast
    omega
  have heq : path ++ (a ++ m :: b) = (path ++ (a ++ [m])) ++ b := by simp
  rw [heq] at hvalid hrecord
  have hlast' : b.getLast? = some z := by
    rw [show a ++ m :: b = (a ++ [m]) ++ b by simp,
      List.getLast?_append_of_ne_nil _ hb] at hlast
    exact hlast
  refine ⟨a ++ [m], List.getLast?_concat, valid_prefix (by simp) hvalid, b, z,
    hlast', hvalid, ?_⟩
  rw [List.dropLast_append_of_ne_nil hb] at hrecord
  exact hrecord

private theorem append_record {path : List ℕ} {x : ℕ} (hpath : ValidPath path)
    (hlast : path.getLast? = some x) (hx : ∀ v ∈ path, v ≤ x) :
    ValidPath (path ++ [x + path.length]) := by
  have hlen : 0 < path.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    simp at hlast
  have h := append_trajectory (f := fun _ => x + path.length) (N := 1)
    hpath hlast (by decide) (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega)
    (fun i hi => by omega) (fun i j hi hj _ => by omega)
    (fun _ _ h => by have := hx _ h; omega)
  simpa [List.ofFn_succ] using h.1

theorem extension_of_record_solver
    (solve : ∀ (path : List ℕ) (x m : ℕ), ValidPath path → path.getLast? = some x →
      (∀ v ∈ path, v ≤ x) → m ∉ path → ∃ route, Suitable path m route)
    (path : List ℕ) (_hpath : ValidPath path) (hlook : HasRecordExtension path)
    (m : ℕ) (hm : m ∉ path) : ∃ route, Suitable path m route := by
  obtain ⟨look, z, hlast, hvalid, hrecord⟩ := hlook
  obtain ⟨b, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  let whole := path ++ (b ++ [z])
  have wholeLast : whole.getLast? = some z := by simp [whole, ← List.append_assoc]
  have bound : ∀ v ∈ whole, v ≤ z := by
    intro v hv
    simp only [whole, List.mem_append, List.mem_singleton] at hv
    rcases hv with hp | hb | rfl
    · exact (hrecord v (by simp [hp])).le
    · exact (hrecord v (by simp [hb])).le
    · rfl
  by_cases hhit : m ∈ b ++ [z]
  · have hmold : m ∈ whole := List.mem_append_right _ hhit
    have hlen : 0 < whole.length := by simp [whole]
    have hvisit : m ∈ (b ++ [z]) ++ [z + whole.length] := List.mem_append_left _ hhit
    apply suitable_of_visit_record hvisit List.getLast?_concat
      (show m < z + whole.length by have := bound m hmold; omega)
    · simpa [whole, List.append_assoc] using append_record hvalid wholeLast bound
    · intro v hv
      have h : v ∈ whole := by simpa [whole, ← List.append_assoc] using hv
      have := bound v h
      omega
  · obtain ⟨r, hr⟩ := solve whole z m hvalid wholeLast bound
      (fun h => (List.mem_append.mp h).elim hm hhit)
    obtain ⟨rend, rfl⟩ := List.getLast?_eq_some_iff.mp hr.1
    refine ⟨(b ++ [z]) ++ (rend ++ [m]), ?_, ?_, ?_⟩
    · simp [← List.append_assoc]
    · simpa [whole, List.append_assoc] using hr.2.1
    · simpa [whole, List.append_assoc] using hr.2.2

end OMA.RecamanStages

namespace OMA.Recaman

/-- Positions after leaving a record. Even indices descend by units in one band,
odd indices ascend by units in the other. -/
def stretchPos (x D i : ℕ) : ℕ :=
  if i % 2 = 0 then x + D - i / 2 else x + 2*D + i / 2 + 1

theorem stretch_start (x D : ℕ) : stretchPos x D 0 = x+D := by simp [stretchPos]

theorem stretch_end (x D k : ℕ) : stretchPos x D (2*k+1) = x+2*D+k+1 := by
  simp [stretchPos] <;> omega

theorem stretch_above {x D k i : ℕ} (hk : k < D) (hi : i < 2*k+2) :
    x < stretchPos x D i := by
  unfold stretchPos
  split <;> omega

theorem stretch_bound {x D k i : ℕ} (hi : i < 2*k+2) :
    stretchPos x D i ≤ x+2*D+k+1 := by
  unfold stretchPos
  split <;> omega

theorem stretch_inj {x D k i j : ℕ} (hk : k < D) (hi : i < 2*k+2)
    (hj : j < 2*k+2) (h : stretchPos x D i = stretchPos x D j) : i=j := by
  unfold stretchPos at h
  split at h <;> split at h <;> omega

theorem stretch_dist {x D k i : ℕ} (hk : k < D) (hi : i < 2*k+1) :
    Nat.dist (stretchPos x D i) (stretchPos x D (i+1)) = D+i+1 := by
  unfold stretchPos Nat.dist
  split <;> split <;> omega

/-- Repeating the full alternating construction multiplies the next step by
three while preserving the signed defect 2*x-3*D. One shortened repeat then
selects the desired congruence class modulo 27. -/
theorem tuning {Reach : ℕ → ℕ → Prop} {x D : ℕ} (m : ℕ)
    (h : Reach x D) (hD : 0 < D)
    (step : ∀ v T k, Reach v T → k < T → Reach (v+2*T+k+1) (T+2*k+2)) :
    ∃ v T K, Reach v T ∧ v=m+1+27*K ∧ 17*K+20≤T := by
  have many (n : ℕ) : ∃ v T, Reach v T ∧ 0<T ∧ D+n≤T ∧ 2*v+3*D=2*x+3*T := by
    induction n with
    | zero => exact ⟨x,D,h,hD,by omega,by omega⟩
    | succ n ih =>
      obtain ⟨v,T,hreach,hpos,hn,he⟩ := ih
      have hs := step v T (T-1) hreach (by omega)
      exact ⟨_,_,hs,by omega,by omega,by omega⟩
  obtain ⟨v,T,hv,hT,hlarge,he⟩ := many (100*(x+m+100))
  let K := (v+3*T-(m+1))/27
  let s := (v+3*T-(m+1))%27
  have hs : s < 27 := Nat.mod_lt _ (by decide)
  have hdecomp : 27*K+s=v+3*T-(m+1) := by
    dsimp only [s,K]
    omega
  let k := T-1-s
  have hk : k < T := by dsimp [k]; omega
  refine ⟨_,_,K,step v T k hv hk,?_,?_⟩ <;> dsimp only [k] <;> omega

end OMA.Recaman

namespace OMA.Recaman

/-- Horizontal coordinate in one of the lanes of the ten-step word
`+-++++----`, followed by a dip to the target and six ascending steps. -/
def dropCell (x D m b r : ℕ) : ℕ :=
  let B : ℤ := (x : ℤ) + D
  let t : ℤ := (D : ℤ) + 1
  let j : ℤ := b
  Int.toNat <| match r with
    | 0 => B - 17*j
    | 1 => B+t - 7*j
    | 2 => B - 17*j - 1
    | 3 => B+t - 7*j + 1
    | 4 => B+2*t + 3*j + 4
    | 5 => B+3*t + 13*j + 8
    | 6 => B+4*t + 23*j + 13
    | 7 => B+3*t + 13*j + 7
    | 8 => B+2*t + 3*j
    | 9 => B+t - 7*j - 8
    | 10 => B - 17*j + 1
    | 11 => B+t - 7*j + 3
    | 12 => B+2*t + 3*j + 6
    | 13 => B+3*t + 13*j + 10
    | 14 => B+4*t + 23*j + 15
    | 15 => B+5*t + 33*j + 21
    | _ => m

def dropBlock (K t : ℕ) := min K (t/10)

def dropSlot (K t : ℕ) :=
  if t ≤ 10*K then t%10 else if t = 10*K+1 then 16 else t-10*K+8

def dropPos (x D m K t : ℕ) : ℕ := dropCell x D m (dropBlock K t) (dropSlot K t)

def dropIndex (K b r : ℕ) : Prop :=
  (b < K ∧ r < 10) ∨ (b = K ∧ (r = 0 ∨ (10 ≤ r ∧ r ≤ 16)))

private theorem validIndex {K t : ℕ} (ht : t ≤ 10*K+7) :
    dropIndex K (dropBlock K t) (dropSlot K t) := by
  unfold dropIndex dropBlock dropSlot
  rw [min_eq_right (by omega)]
  split_ifs <;> omega

private theorem indexUnique {K i j : ℕ} (hi : i ≤ 10*K+7) (hj : j ≤ 10*K+7)
    (b : dropBlock K i = dropBlock K j) (r : dropSlot K i = dropSlot K j) : i=j := by
  unfold dropBlock at b
  unfold dropSlot at r
  rw [min_eq_right (by omega), min_eq_right (by omega)] at b
  split_ifs at r <;> omega

set_option maxHeartbeats 6000000 in
private theorem cellInjective {x D m K b c r s : ℕ} (hD : 17*K+20 ≤ D)
    (hx : x = m+1+27*K) (hb : dropIndex K b r) (hc : dropIndex K c s)
    (he : dropCell x D m b r = dropCell x D m c s) : b=c ∧ r=s := by
  unfold dropIndex at hb hc
  have hr : r ≤ 16 := by omega
  have hs : s ≤ 16 := by omega
  interval_cases r <;> interval_cases s <;> simp only [dropCell] at he <;> omega

theorem dropPosInjective {x D m K i j : ℕ} (hD : 17*K+20 ≤ D)
    (hx : x = m+1+27*K) (hi : i ≤ 10*K+7) (hj : j ≤ 10*K+7)
    (he : dropPos x D m K i = dropPos x D m K j) : i=j := by
  have h := cellInjective hD hx (validIndex hi) (validIndex hj) he
  exact indexUnique hi hj h.1 h.2


private theorem dropPos_block {x D m K b r : ℕ} (hb : b < K) (hr : r < 10) :
    dropPos x D m K (10*b+r) = dropCell x D m b r := by
  unfold dropPos dropBlock dropSlot
  rw [if_pos (by omega)]
  congr 1 <;> omega

private theorem dropPos_post {x D m K r : ℕ} (hr : r ≤ 7) :
    dropPos x D m K (10*K+r) = dropCell x D m K
      (if r = 0 then 0 else if r = 1 then 16 else r+8) := by
  unfold dropPos dropBlock dropSlot
  congr 1
  · omega
  · split_ifs <;> omega

theorem dropPos_start (x D m K : ℕ) : dropPos x D m K 0 = x+D := by
  simp [dropPos, dropBlock, dropSlot, dropCell]
  omega

theorem dropPos_target (x D m K : ℕ) : dropPos x D m K (10*K+1) = m := by
  rw [dropPos_post (by decide : 1 ≤ 7)]
  simp [dropCell]

theorem dropPos_above {x D m K i : ℕ} (hD : 17*K+20 ≤ D) (hi : i ≤ 10*K+7)
    (hne : i ≠ 10*K+1) : x < dropPos x D m K i := by
  have idx := validIndex hi
  let r := dropSlot K i
  let b := dropBlock K i
  have hr : r ≤ 15 := by
    dsimp [r,dropSlot]
    split_ifs <;> omega
  have hb : b ≤ K := by dsimp [b,dropBlock]; omega
  change x < dropCell x D m b r
  generalize r = rr at hr ⊢
  interval_cases rr <;> simp only [dropCell] <;> omega

theorem dropPos_record {x D m K i : ℕ} (hD : 17*K+20 ≤ D) (hx : x = m+1+27*K)
    (hi : i < 10*K+7) : dropPos x D m K i < dropPos x D m K (10*K+7) := by
  rw [dropPos_post (by decide : 7 ≤ 7)]
  let r := dropSlot K i
  let b := dropBlock K i
  have hr : r ≤ 14 ∨ r = 16 := by
    dsimp [r,dropSlot]
    split_ifs <;> omega
  have hb : b ≤ K := by dsimp [b,dropBlock]; omega
  change dropCell x D m b r < dropCell x D m K 15
  generalize r = rr at hr ⊢
  rcases hr with hr | rfl
  · interval_cases rr <;> simp only [dropCell] <;> omega
  · simp only [dropCell]; omega

theorem dropPos_dist {x D m K i : ℕ} (hD : 17*K+20 ≤ D) (hx : x = m+1+27*K)
    (hi : i < 10*K+7) : Nat.dist (dropPos x D m K i) (dropPos x D m K (i+1)) = D+i+1 := by
  by_cases hcore : i < 10*K
  · obtain ⟨b,r,hb,hr,rfl⟩ : ∃ b r : ℕ, b < K ∧ r < 10 ∧ i = 10*b+r :=
      ⟨i/10,i%10,by omega,by omega,by omega⟩
    rw [dropPos_block hb hr]
    by_cases hlast : r=9
    · subst r
      have e : 10*b+9+1=10*(b+1)+0 := by omega
      rw [e]
      by_cases hend : b+1=K
      · subst K
        rw [dropPos_post (by decide : 0 ≤ 7)]
        simp only [if_true, dropCell, Nat.dist]
        omega
      · rw [dropPos_block (by omega : b+1<K) (by decide : 0<10)]
        simp only [dropCell, Nat.dist]
        omega
    · rw [Nat.add_assoc, dropPos_block hb (by omega : r+1<10)]
      interval_cases r <;> simp only [dropCell, Nat.dist] <;> omega
  · obtain ⟨r,hr,rfl⟩ : ∃ r : ℕ, r<7 ∧ i=10*K+r := ⟨i-10*K,by omega,by omega⟩
    rw [dropPos_post (by omega : r≤7), Nat.add_assoc, dropPos_post (by omega : r+1≤7)]
    interval_cases r <;> simp [dropCell, Nat.dist] <;> omega

end OMA.Recaman

namespace OMA.Recaman
open OMA.S_oeis_a356080 OMA.RecamanStages

/-- A prefix may be extended to a path of length D whose last vertex is its maximum. -/
private def Reach (p : List ℕ) (x D : ℕ) : Prop :=
  ∃ tail : List ℕ, ValidPath (p++tail) ∧ (p++tail).getLast? = some x ∧
    (∀ v ∈ p++tail, v ≤ x) ∧ (p++tail).length = D

private theorem stretch_reach {p : List ℕ} {x D k : ℕ} (hr : Reach p x D) (hk : k<D) :
    Reach p (x+2*D+k+1) (D+2*k+2) := by
  obtain ⟨tail, hvalid, hlast, hmax, hlen⟩ := hr
  let n := 2*k+2
  let f := stretchPos x D
  let r := List.ofFn (fun i : Fin n => f i.val)
  have happ := append_trajectory (N:=n) (f:=f) hvalid hlast (by dsimp [n]; omega)
    (by rw [hlen]; dsimp [f]; rw [stretch_start]; simp [Nat.dist])
    (fun i hi => by rw [hlen]; exact stretch_dist hk (by dsimp [n] at hi; omega))
    (fun i j hi hj he => stretch_inj hk hi hj he)
    (fun i hi h => by have h1 := hmax _ h; have h2 := stretch_above (x:=x) hk hi; exact (Nat.not_lt_of_ge h1) h2)
  have he : f (n-1) = x+2*D+k+1 := by
    dsimp [f,n]
    exact stretch_end x D k
  refine ⟨tail++r, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using happ.1
  · simpa only [he, List.append_assoc] using happ.2
  · intro v hv
    rw [← List.append_assoc] at hv
    rcases List.mem_append.mp hv with ho | hn
    · have := hmax v ho; omega
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact stretch_bound i.isLt
  · rw [← List.append_assoc, List.length_append, hlen]
    simp [r,n]; omega

theorem solve_after_tuning
    (drop : ∀ (p : List ℕ) (x m K : ℕ), ValidPath p → p.getLast?=some x →
      (∀ v∈p,v≤x) → m∉p → x=m+1+27*K → 17*K+20≤p.length → ∃ route, Suitable p m route)
    (p : List ℕ) (x m : ℕ) (hp : ValidPath p) (hl : p.getLast?=some x)
    (hb : ∀ v∈p,v≤x) (hm : m∉p) : ∃ route, Suitable p m route := by
  have hinit : Reach p x p.length := ⟨[], by simpa, by simpa, by simpa, by simp⟩
  have hlen : 0<p.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    simp at hl
  obtain ⟨v,T,K,⟨tail,hvalid,hlast,hmax,hT⟩,hphase,hgap⟩ :=
    tuning m hinit hlen (fun _ _ _ hr hk => stretch_reach hr hk)
  by_cases hit : m∈tail
  · have hn : tail ≠ [] := by rintro rfl; simp at hit
    have hlast' : tail.getLast?=some v := by
      rwa [List.getLast?_append_of_ne_nil _ hn] at hlast
    exact suitable_of_visit_record hit hlast' (by omega) hvalid
      (strict_dropLast hvalid.2.1 hlast hmax)
  · obtain ⟨r,hr⟩ := drop (p++tail) v m K hvalid hlast hmax
      (fun h => (List.mem_append.mp h).elim hm hit) hphase (hT ▸ hgap)
    obtain ⟨r0,rfl⟩ := List.getLast?_eq_some_iff.mp hr.1
    refine ⟨tail ++ (r0++[m]), ?_, ?_, ?_⟩
    · simp [← List.append_assoc]
    · simpa only [List.append_assoc] using hr.2.1
    · simpa only [List.append_assoc] using hr.2.2

end OMA.Recaman

namespace OMA.Recaman

open OMA.S_oeis_a356080 OMA.RecamanStages

/-- The repeated balanced word reaches the missing value and subsequently
finishes at a new record. All intermediate visits except the requested
missing value stay strictly above the old record. -/
theorem drop_suitable {p : List ℕ} {x m K : ℕ} (hv : ValidPath p)
    (hx : p.getLast? = some x) (hmax : ∀ v ∈ p, v ≤ x) (hm : m ∉ p)
    (ht : x=m+1+27*K) (hD : 17*K+20 ≤ p.length) : ∃ route, Suitable p m route := by
  let last := 10*K+7
  let N := last+1
  let f := dropPos x p.length m K
  let tail := List.ofFn (fun i : Fin N => f i.val)
  have last_above : x < f last := dropPos_above hD (by dsimp [last]; omega) (by dsimp [last]; omega)
  have trace := append_trajectory (N := N) (f := f) hv hx (by dsimp [N]; omega)
    (by change Nat.dist x (dropPos x p.length m K 0) = _
        rw [dropPos_start, Nat.dist_eq_sub_of_le (by omega)]; omega)
    (fun i hi => dropPos_dist hD ht (by dsimp [N,last] at hi; omega))
    (fun i j hi hj he => dropPosInjective hD ht (by dsimp [N,last] at hi; omega)
      (by dsimp [N,last] at hj; omega) he)
    (fun i hi hin => by
      by_cases hhit : i=10*K+1
      · subst i
        exact hm (by simpa [f,dropPos_target] using hin)
      · have h := dropPos_above (x := x) (m := m) hD (by dsimp [N,last] at hi; omega) hhit
        exact (Nat.not_le_of_gt h) (hmax _ hin))
  have valid : ValidPath (p ++ tail) := trace.1
  have wholeLast : (p ++ tail).getLast? = some (f last) := by simpa [N,tail] using trace.2
  have tailne : tail ≠ [] := by simp [tail,N]
  have tailLast : tail.getLast? = some (f last) := by
    rwa [List.getLast?_append_of_ne_nil _ tailne] at wholeLast
  have visit : m ∈ tail := by
    apply List.mem_ofFn.mpr
    exact ⟨⟨10*K+1,by dsimp [N,last]; omega⟩,dropPos_target x p.length m K⟩
  apply suitable_of_visit_record visit tailLast (by omega) valid
  intro v hv'
  have hne : v ≠ f last := by
    obtain ⟨pref, e⟩ := List.getLast?_eq_some_iff.mp wholeLast
    rw [e] at hv'
    have nd := valid.2.1
    rw [e] at nd
    simpa using fun he : v = f last => (List.nodup_append.mp nd).2.2 v (by simpa using hv') (f last) (by simp) he
  have mem : v ∈ p ++ tail := List.dropLast_subset _ hv'
  rcases List.mem_append.mp mem with hold | hnew
  · exact lt_of_le_of_lt (hmax _ hold) last_above
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hnew
    have hilt := i.isLt
    have hi : i.val ≠ last := by intro he; apply hne; exact congrArg f he
    exact dropPos_record hD ht (by dsimp [N,last] at hilt hi; omega)

end OMA.Recaman

theorem OMA.solution : type_of% @OMA.S_oeis_a356080.main := by
  apply OMA.RecamanStages.stages_of_extension
  apply OMA.RecamanStages.extension_of_record_solver
  apply OMA.Recaman.solve_after_tuning
  intro p x m K
  exact OMA.Recaman.drop_suitable
