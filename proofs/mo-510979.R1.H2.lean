import OMAReductions.R_mo_510979_R1
import Mathlib

/-!
# Optimal token trades on a product of two finite sets

First run the inner schedule on every row. For each outer trade, exchange the two
rows column by column, then run an inner schedule in each newly arrived row.
-/

namespace SwapVisits
abbrev Trades (A : Type*) := List (A × A)
def run {A T : Type*} [DecidableEq A] (s : A → T) (w : Trades A) : A → T :=
  w.foldl (fun st p j => st (Equiv.swap p.1 p.2 j)) s
def Seen {A T : Type*} [DecidableEq A] (s : A → T) (w : Trades A) (i : A) (j : T) : Prop :=
  ∃ u v : Trades A, w = u ++ v ∧ run s u i = j
def Valid {A : Type*} (w : Trades A) : Prop := ∀ p ∈ w, p.1 ≠ p.2
def Covers {A : Type*} [DecidableEq A] (w : Trades A) : Prop := ∀ i j : A, Seen id w i j
def Rows {A B : Type*} (s : A × B → A × B) (f : A → A) : Prop :=
  ∀ a, ∃ e : Equiv.Perm B, ∀ b, s (a,b) = (f a,e b)
def inner {A B : Type*} (a : A) (w : Trades B) : Trades (A × B) :=
  w.map fun p => ((a,p.1),(a,p.2))
def rowSwap {A B : Type*} (a c : A) (bs : List B) : Trades (A × B) :=
  bs.map fun b => ((a,b),(c,b))
theorem run_append {A T : Type*} [DecidableEq A] (s : A → T) (u v : Trades A) :
    run s (u ++ v) = run (run s u) v := List.foldl_append
end SwapVisits

namespace SwapVisits

theorem run_postcompose {A T U : Type*} [DecidableEq A] (g : T → U) (s : A → T)
    (w : Trades A) : run (g ∘ s) w = g ∘ run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih => exact ih (fun i => s (Equiv.swap p.1 p.2 i))

private theorem inner_swap_apply {A B : Type*} [DecidableEq A] [DecidableEq B]
    (a : A) (i j k : B) :
    Equiv.swap (a,i) (a,j) (a,k) = (a,Equiv.swap i j k) := by
  by_cases hk : k = i
  · subst k
    simp
  · by_cases hj : k = j
    · subst k
      simp
    · simp [Equiv.swap_apply_def, hk, hj]

theorem run_inner_apply {A B T : Type*} [DecidableEq A] [DecidableEq B]
    (s : A × B → T) (a : A) (w : Trades B) (b : B) :
    run s (inner a w) (a,b) = run (fun k => s (a,k)) w b := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    change run (fun i => s (Equiv.swap (a,p.1) (a,p.2) i)) (inner a w) (a,b) =
      run (fun k => s (a,Equiv.swap p.1 p.2 k)) w b
    rw [ih]
    simp only [inner_swap_apply]

theorem rows_inner {A B : Type*} [DecidableEq A] [DecidableEq B]
    {s : A × B → A × B} {f : A → A} (hs : Rows s f) (a : A) (w : Trades B) :
    Rows (run s (inner a w)) f := by
  induction w generalizing s with
  | nil => exact hs
  | cons p w ih =>
    apply ih
    intro c
    obtain ⟨e, he⟩ := hs c
    by_cases h : c = a
    · subst c
      refine ⟨(Equiv.swap p.1 p.2).trans e, ?_⟩
      intro b
      change s (Equiv.swap (a,p.1) (a,p.2) (a,b)) = (f a,e (Equiv.swap p.1 p.2 b))
      rw [inner_swap_apply, he]
    · refine ⟨e, ?_⟩
      intro b
      change s (Equiv.swap (a,p.1) (a,p.2) (c,b)) = (f c,e b)
      simpa [Equiv.swap_apply_def, h] using he b

theorem seen_inner {A B : Type*} [DecidableEq A] [DecidableEq B]
    {s : A × B → A × B} {f : A → A} (hs : Rows s f) (a : A)
    {w : Trades B} (hw : Covers w) (b j : B) : Seen s (inner a w) (a,b) (f a,j) := by
  obtain ⟨e,he⟩ := hs a
  obtain ⟨u,v,huv,hu⟩ := hw b (e.symm j)
  refine ⟨inner a u,inner a v,by simp [inner, huv], ?_⟩
  rw [run_inner_apply]
  let g : B → A × B := fun k => s (a,k)
  change run (g ∘ id) u b = (f a,j)
  rw [run_postcompose]
  change s (a,run id u b) = (f a,j)
  rw [hu, he, e.apply_symm_apply]

theorem valid_inner {A B : Type*} (a : A) {w : Trades B} (hw : Valid w) :
    Valid (inner a w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact fun h => hw q hq (congrArg Prod.snd h)

theorem length_inner {A B : Type*} (a : A) (w : Trades B) :
    (inner a w).length = w.length := by simp [inner]

end SwapVisits

namespace SwapVisits

variable {A B T : Type*}

theorem rowSwap_length (a c : A) (bs : List B) :
    (rowSwap a c bs).length = bs.length := by simp [rowSwap]

theorem rowSwap_valid {a c : A} (hac : a ≠ c) (bs : List B) :
    Valid (rowSwap a c bs) := by
  intro p hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
  exact fun h => hac (congrArg Prod.fst h)

variable [DecidableEq A] [DecidableEq B]

private theorem run_rowSwap_partial (s : A × B → T) (a c : A) (bs : List B)
    (hn : bs.Nodup) (i : A) (b : B) :
    run s (rowSwap a c bs) (i,b) =
      if b ∈ bs then s (Equiv.swap a c i,b) else s (i,b) := by
  induction bs generalizing s with
  | nil => simp [rowSwap, run]
  | cons d ds ih =>
    obtain ⟨hd, ht⟩ := List.nodup_cons.mp hn
    change run (fun p => s (Equiv.swap (a,d) (c,d) p)) (rowSwap a c ds) (i,b) = _
    rw [ih _ ht]
    by_cases h : b = d
    · subst d
      by_cases ha : i = a <;> by_cases hc : i = c <;>
        simp [hd, Equiv.swap_apply_def, ha, hc]
    · by_cases hb : b ∈ ds <;> simp [hb, h, Equiv.swap_apply_def]

theorem run_rowSwap (s : A × B → T) (a c : A) (bs : List B)
    (hn : bs.Nodup) (hall : ∀ b, b ∈ bs) (i : A) (b : B) :
    run s (rowSwap a c bs) (i,b) = s (Equiv.swap a c i,b) := by
  simpa [hall b] using run_rowSwap_partial s a c bs hn i b

theorem rows_rowSwap {s : A × B → A × B} {f : A → A} (hs : Rows s f)
    (a c : A) (bs : List B) (hn : bs.Nodup) (hall : ∀ b, b ∈ bs) :
    Rows (run s (rowSwap a c bs)) (fun i => f (Equiv.swap a c i)) := by
  intro i
  obtain ⟨e, he⟩ := hs (Equiv.swap a c i)
  exact ⟨e, fun b => (run_rowSwap s a c bs hn hall i b).trans (he b)⟩

end SwapVisits

namespace SwapVisits
variable {A B T : Type*} [DecidableEq A] [DecidableEq B]

private theorem seen_left {s : A → T} {u : Trades A} (v : Trades A) {i : A} {j : T}
    (h : Seen s u i j) : Seen s (u ++ v) i j := by
  obtain ⟨p,q,rfl,h⟩ := h
  exact ⟨p,q++v,List.append_assoc ..,h⟩

private theorem seen_right {s : A → T} (u : Trades A) {v : Trades A} {i : A} {j : T}
    (h : Seen (run s u) v i j) : Seen s (u ++ v) i j := by
  obtain ⟨p,q,rfl,h⟩ := h
  exact ⟨u++p,q,(List.append_assoc ..).symm,by rwa [run_append]⟩

private theorem seen_end (s : A → T) (u : Trades A) (i : A) : Seen s u i (run s u i) :=
  ⟨u,[],(List.append_nil _).symm,rfl⟩

private theorem seen_last {s : A → T} {u : Trades A} {p : A × A} {i : A} {j : T}
    (h : Seen s (u ++ [p]) i j) : Seen s u i j ∨ run s (u ++ [p]) i = j := by
  obtain ⟨l,r,eq,visit⟩ := h
  by_cases hlen : l.length ≤ u.length
  · left
    have htake : u.take l.length = l := by
      rw [← List.take_append_of_le_length (l₂ := [p]) hlen, eq, List.take_left]
    exact ⟨u.take l.length, u.drop l.length, (List.take_append_drop ..).symm, by rw [htake]; exact visit⟩
  · right
    have lengths := congrArg List.length eq
    simp only [List.length_append, List.length_singleton] at lengths
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [eq,this] using visit

omit [DecidableEq A] in
private theorem valid_append {u v : Trades A} (hu : Valid u) (hv : Valid v) : Valid (u ++ v) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hu p) (hv p)

private theorem prepare (as : List A) (w : Trades B) (hw : Valid w) (hc : Covers w)
    (s : A × B → A × B) (f : A → A) (hs : Rows s f) :
    ∃ v : Trades (A × B), Valid v ∧ v.length = as.length*w.length ∧ Rows (run s v) f ∧
      ∀ a ∈ as, ∀ b j : B, Seen s v (a,b) (f a,j) := by
  induction as generalizing s with
  | nil => exact ⟨[],by simp [Valid],by simp,hs,by simp⟩
  | cons a as ih =>
    let u := inner a w
    obtain ⟨v,hv,lv,rv,sv⟩ := ih (run s u) (rows_inner hs a w)
    refine ⟨u++v, valid_append (valid_inner a hw) hv, ?_, ?_, ?_⟩
    · simp [u,length_inner,lv, Nat.add_mul, Nat.add_comm]
    · rwa [run_append]
    · intro i hi b j
      rcases List.mem_cons.mp hi with rfl | h
      · exact seen_left v (seen_inner hs i hc b j)
      · exact seen_right u (sv i h b j)

private theorem product_prefix {m n : ℕ} (w : Trades (Fin n)) (hw : Valid w) (hc : Covers w)
    (xs : Trades (Fin m)) (hx : Valid xs) :
    ∃ p : Trades (Fin m × Fin n), Valid p ∧
      p.length = m*w.length + xs.length*(n+2*w.length) ∧
      Rows (run id p) (run id xs) ∧
      ∀ i j, Seen id xs i j → ∀ b k : Fin n, Seen id p (i,b) (j,k) := by
  induction xs using List.reverseRecOn with
  | nil =>
    have hId : Rows (id : Fin m × Fin n → _) id := fun _ => ⟨Equiv.refl _, fun _ => rfl⟩
    obtain ⟨p,hp,lp,rp,sp⟩ := prepare (List.finRange m) w hw hc id id hId
    refine ⟨p,hp,by simpa using lp,rp,?_⟩
    rintro i j ⟨pre,post,eq,h⟩ b k
    have em : pre = [] := (List.append_eq_nil_iff.mp eq.symm).1
    have : i = j := by simpa [em,run] using h
    exact this ▸ sp i (List.mem_finRange _) b k
  | append_singleton xs pair ih =>
    rcases pair with ⟨a,c⟩
    have hxs : Valid xs := fun q h => hx q (List.mem_append_left _ h)
    have hac : a ≠ c := hx (a,c) (by simp)
    obtain ⟨p,hp,lp,rp,sp⟩ := ih hxs
    let q := rowSwap a c (List.finRange n)
    let f := fun i => run id xs (Equiv.swap a c i)
    have rq : Rows (run (run id p) q) f :=
      rows_rowSwap rp a c _ (List.nodup_finRange _) List.mem_finRange
    obtain ⟨v,hv,lv,rv,sv⟩ := prepare [a,c] w hw hc (run (run id p) q) f rq
    refine ⟨(p++q)++v,valid_append (valid_append hp (rowSwap_valid hac _)) hv,?_,?_,?_⟩
    · simp [lp,lv,q,rowSwap_length, Nat.add_mul]
      ring
    · rw [run_append,run_append]
      simpa [run_append,f,run] using rv
    · intro i j hij b k
      rcases seen_last hij with old | newval
      · exact seen_left v (seen_left q (sp i j old b k))
      have newj : f i = j := by simpa [run_append,run,f] using newval
      by_cases merged : i = a ∨ i = c
      · apply seen_right (p++q)
        rw [run_append, ← newj]
        exact sv i (by simpa using merged) b k
      · have hi : i ≠ a ∧ i ≠ c := not_or.mp merged
        have prev : run id xs i = j := by simpa [f, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2] using newj
        exact seen_left v (seen_left q (sp i j (prev ▸ seen_end id xs i) b k))

end SwapVisits

namespace SwapVisits

private def liftTrades {A B : Type*} (e : A ≃ B) (w : Trades A) : Trades B :=
  w.map (fun p => (e p.1,e p.2))

private theorem lift_run {A B : Type*} [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    (u : Trades A) (s : A → A) (t : B → B) (ht : ∀ i, t (e i) = e (s i)) (i : A) :
    run t (liftTrades e u) (e i) = e (run s u i) := by
  induction u generalizing s t with
  | nil => exact ht i
  | cons p u ih =>
    change run (fun j => t (Equiv.swap (e p.1) (e p.2) j)) (liftTrades e u) (e i) = _
    apply ih
    intro j
    change t (Equiv.swap (e p.1) (e p.2) (e j)) = e (s (Equiv.swap p.1 p.2 j))
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp_all

private theorem lift_covers {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (w : Trades A) (h : Covers w) : Covers (liftTrades e w) := by
  intro i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  obtain ⟨u,v,rfl,vis⟩ := h a b
  exact ⟨liftTrades e u, liftTrades e v, by simp [liftTrades],
    by rw [lift_run e u id id (fun _ => rfl),vis]⟩

private theorem complete_iff {n : ℕ} (w : Trades (Fin n)) :
    OMA.S_mo_510979.Complete w ↔ Valid w ∧ Covers w := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro all i j
    obtain ⟨t,ht⟩ := all i j
    exact ⟨w.take t.val,w.drop t.val,(List.take_append_drop ..).symm,ht⟩
  · intro all i j
    obtain ⟨u,v,rfl,hu⟩ := all i j
    refine ⟨⟨u.length, by simp⟩,?_⟩
    simpa only [OMA.S_mo_510979.tokenAt,List.take_left,run] using hu

private theorem productChoose (m n : ℕ) :
    m*n.choose 2 + m.choose 2*(n+2*n.choose 2) = (m*n).choose 2 := by
  apply (Nat.cast_inj (R := ℚ)).mp
  push_cast
  simp only [Nat.cast_choose_two, Nat.cast_mul]
  ring

theorem optimal_product {m n : ℕ}
    (hm : ∃ u : Trades (Fin m), u.length = m.choose 2 ∧ OMA.S_mo_510979.Complete u)
    (hn : ∃ w : Trades (Fin n), w.length = n.choose 2 ∧ OMA.S_mo_510979.Complete w) :
    ∃ p : Trades (Fin (m*n)), p.length = (m*n).choose 2 ∧ OMA.S_mo_510979.Complete p := by
  obtain ⟨u,lu,hu⟩ := hm
  obtain ⟨w,lw,hw⟩ := hn
  obtain ⟨vu,cu⟩ := (complete_iff u).mp hu
  obtain ⟨vw,cw⟩ := (complete_iff w).mp hw
  obtain ⟨p,vp,lp,_,hp⟩ := product_prefix w vw cw u vu
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  refine ⟨liftTrades e p, ?_, (complete_iff _).mpr ⟨?_,?_⟩⟩
  · simpa [liftTrades,lp,lu,lw] using productChoose m n
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact fun h => vp q hq (e.injective h)
  · apply lift_covers
    rintro ⟨i,b⟩ ⟨j,k⟩
    exact hp i j (cu i j) b k

end SwapVisits

theorem OMA.solution : OMA.R_mo_510979_R1.H2 := by
  intro m n hm hn
  exact SwapVisits.optimal_product hm hn
